(* ========================================================================= *)
(* Mixing tests: the relation beal_wp_test_mix k A a b x y z (the same       *)
(* commands, the tops of z at most a times the tops of x plus b times the    *)
(* tops of y), the interpolation of the readings and of the prices along a   *)
(* mix, convexity and continuity of the price along a family of tests, the   *)
(* reading of a test scaled by zero, and the positive sublinearity of the    *)
(* cold price of a system.                                                   *)
(*                                                                           *)
(*   beal_wp_test_mix k A a b x y z    the mix relation (inductive)          *)
(*     BEAL_WP_TEST_MIX_ZERO, _RUN, _ADD (the rules), BEAL_WP_TEST_MIX_SUM,  *)
(*     _SCALE, _REFL, _PAD_LEFT, _RESCALE                                    *)
(*   Interpolation: BEAL_WP_TEST_MIX_INTERP, BEAL_WP_TEST_PRICE_AT_MIX,      *)
(*     _CONVEX_COST, _CONTINUOUS_COST                                        *)
(*   Scaling by zero: BEAL_WP_TEST_READ_SCALE_ZERO_OF,                       *)
(*     BEAL_WP_TEST_PURE_READ_SCALE_ZERO, BEAL_WP_TEST_READ_SCALE_ZERO       *)
(*   The cold price of a system: BEAL_WP_SYSTEM_C_SCALE_NONNEG, _C_MIX,      *)
(*     _C_ADD_SCALE_ZERO                                                     *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - beal_wp_test_mix is an inductive predicate on raw tests (multiplicity   *)
(*   functions) with the field k and the environment A as parameters: the    *)
(*   rule _RUN has the typing beal_wp_cmd k A c of the command, so that      *)
(*   beal_wp_test_mix k A a b x y z implies that x, y, z are tests on A      *)
(*   (BEAL_WP_TEST_MIX_TEST), and no statement about a mix needs separate    *)
(*   validity hypotheses. The rules are the three statements                 *)
(*   BEAL_WP_TEST_MIX_ZERO, _RUN, _ADD; induction is BEAL_WP_TEST_MIX_INDUCT *)
(*   (to have the validity of the tests in the step for _ADD, the proofs     *)
(*   below take the strong form of the induction, which keeps the two        *)
(*   mixes of the step, and BEAL_WP_TEST_MIX_TEST).                          *)
(* - s in [0,1] is &0 <= s /\ s <= &1; convexity of f on the line is         *)
(*   f real_convex_on (:real) and continuity is                              *)
(*   f real_continuous_on (:real) (Multivariate/realanalysis.ml;             *)
(*   BEAL_WP_TEST_PRICE_AT_CONTINUOUS_COST is by REAL_CONVEX_ON_CONTINUOUS). *)
(* - A scaled model is Z:beal_sm with beal_sm_scaled_model k v kappa Z; its  *)
(*   window laws are the hypothesis beal_sm_window_laws k v kappa Z in       *)
(*   exactly the four statements that need them (BEAL_WP_TEST_MIX_INTERP and *)
(*   the three on the reading of a test scaled by zero). Readings are        *)
(*   readings of beal_sm_series Z on the constant family (\i. A); the least  *)
(*   reading is beal_pc_read_bot (beal_sm_series Z) (\i. A).                 *)
(* - That b is simulated at (v, kappa) is                                    *)
(*   beal_wp_test_price_at (:B) (:I) k b v kappa; a system P is the          *)
(*   hypothesis beal_wp_system (:B) (:I) k P                                 *)
(*   (Beal/beal_window_price_system.ml).                                     *)
(* - The profile laws (BEAL_WP_TEST_PRICE_AT_MIX, _CONVEX_COST,              *)
(*   _CONTINUOUS_COST and the theorems BEAL_WP_SYSTEM_C_...): the statements *)
(*   have the typing only; Beal/beal_profile_existence.ml has its needs      *)
(*   line below. The laws enter in three statements only:                    *)
(*   BEAL_WP_TEST_PRICE_AT_MIX, BEAL_WP_SYSTEM_C_SCALE_NONNEG,               *)
(*   BEAL_WP_SYSTEM_C_ADD_SCALE_ZERO. Each has its form .._OF_LAWS (the      *)
(*   window laws of the scaled models as a hypothesis) and follows from it   *)
(*   with BEAL_PROFILES_LAWS, as the head of Beal/beal_profile_rules.ml      *)
(*   says. The later statements are proved from the three as stated.         *)
(* - BEAL_WP_TEST_MIX_SCALE, _REFL, _PAD_LEFT have the hypothesis            *)
(*   beal_wp_test k A x.                                                     *)
(* - BEAL_WP_TEST_MIX_SUM: the index set is a set s of any type J with       *)
(*   FINITE s.                                                               *)
(* - BEAL_WP_TEST_MIX_RESCALE: i, j are real numbers, annotated.             *)
(* Inputs: Beal/beal_window_price_price.ml                                   *)
(* (BEAL_WP_TEST_PRICE_AT_COST_CONGR, _COST_INTERP, _COST_ZERO; through it   *)
(* Beal/beal_window_price_system.ml: beal_wp_test_price_at, beal_wp_system,  *)
(* and Beal/beal_window_price_local.ml: BEAL_WP_CMD_INTERP_READ,             *)
(* BEAL_WP_TAP_READ_ZERO, BEAL_WP_WIN_READ_ZERO); the public reading laws    *)
(* BEAL_PC_READ_INTERP_REFL, _INTERP_SUP, _SUP_BOT, BEAL_PC_READ_BOT; the    *)
(* profile laws of Beal/beal_profile_existence.ml.                           *)
(* Arithmetic priority: real. No natural-number binder in the file.          *)
(* ========================================================================= *)
(* Pruned for this repository: 25 of the 29 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_window_price_price.ml";;
needs "Beal/beal_profile_existence.ml";;     (* the profile laws *)
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The mix relation with the weights a, b: keep commands and combine tops    *)
(* (or lower the tops). Typically a and b are weights summing to one, for    *)
(* convexity; or both are one, for recession.                                *)
(* ------------------------------------------------------------------------- *)

let BEAL_WP_TEST_MIX_RULES,BEAL_WP_TEST_MIX_INDUCT,BEAL_WP_TEST_MIX_CASES =
 new_inductive_definition
 `beal_wp_test_mix (k:K ring) (A:beal_env) (a:real) (b:real)
    (beal_wp_test_zero:beal_wp_test) beal_wp_test_zero beal_wp_test_zero /\
  (!c h h' H.
        beal_wp_cmd k A c /\ H <= a * h + b * h'
        ==> beal_wp_test_mix k A a b (beal_wp_test_run c h)
              (beal_wp_test_run c h') (beal_wp_test_run c H)) /\
  (!x y z x' y' z'.
        beal_wp_test_mix k A a b x y z /\ beal_wp_test_mix k A a b x' y' z'
        ==> beal_wp_test_mix k A a b (beal_wp_test_add x x')
              (beal_wp_test_add y y') (beal_wp_test_add z z'))`;;

(* The three rules, one by one *)
let BEAL_WP_TEST_MIX_ZERO = prove
 (`!(k:K ring) A a b.
        beal_wp_test_mix k A a b beal_wp_test_zero beal_wp_test_zero
                         beal_wp_test_zero`,
  REWRITE_TAC[BEAL_WP_TEST_MIX_RULES]);;

let BEAL_WP_TEST_MIX_RUN = prove
 (`!(k:K ring) A a b c h h' H.
        beal_wp_cmd k A c /\ H <= a * h + b * h'
        ==> beal_wp_test_mix k A a b (beal_wp_test_run c h)
              (beal_wp_test_run c h') (beal_wp_test_run c H)`,
  REWRITE_TAC[BEAL_WP_TEST_MIX_RULES]);;

let BEAL_WP_TEST_MIX_ADD = prove
 (`!(k:K ring) A a b x y z x' y' z'.
        beal_wp_test_mix k A a b x y z /\ beal_wp_test_mix k A a b x' y' z'
        ==> beal_wp_test_mix k A a b (beal_wp_test_add x x')
              (beal_wp_test_add y y') (beal_wp_test_add z z')`,
  REWRITE_TAC[BEAL_WP_TEST_MIX_RULES]);;

(* The three arguments of a mix are tests on A *)
let BEAL_WP_TEST_MIX_TEST = prove
 (`!(k:K ring) A a b x y z.
        beal_wp_test_mix k A a b x y z
        ==> beal_wp_test k A x /\ beal_wp_test k A y /\ beal_wp_test k A z`,
  REPLICATE_TAC 4 GEN_TAC THEN MATCH_MP_TAC BEAL_WP_TEST_MIX_INDUCT THEN
  SIMP_TAC[BEAL_WP_TEST_ZERO; BEAL_WP_TEST_RUN; BEAL_WP_TEST_ADD]);;

let BEAL_WP_TEST_MIX_SUM = prove
 (`!(k:K ring) A a b (s:J->bool) x y z.
        FINITE s /\
        (!i. i IN s ==> beal_wp_test_mix k A a b (x i) (y i) (z i))
        ==> beal_wp_test_mix k A a b (beal_wp_test_sum k A s x)
              (beal_wp_test_sum k A s y) (beal_wp_test_sum k A s z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  SPEC_TAC(`s:J->bool`,`s:J->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN ASM_SIMP_TAC[BEAL_WP_TEST_SUM_CLAUSES;
    BEAL_WP_TEST_MIX_ZERO; FORALL_IN_INSERT; BEAL_WP_TEST_MIX_TEST;
    BEAL_WP_TEST_MIX_ADD]);;

let BEAL_WP_TEST_MIX_SCALE = prove
 (`!(k:K ring) A a b x r s t.
        beal_wp_test k A x /\ t = a * r + b * s
        ==> beal_wp_test_mix k A a b (beal_wp_test_scale r x)
              (beal_wp_test_scale s x) (beal_wp_test_scale t x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  DISCH_TAC THEN DISCH_THEN SUBST1_TAC THEN POP_ASSUM MP_TAC THEN
  SPEC_TAC(`x:beal_wp_test`,`x:beal_wp_test`) THEN
  MATCH_MP_TAC BEAL_WP_TEST_INDUCT THEN
  ASM_SMT_TAC[BEAL_WP_TEST_SCALE_ZERO; BEAL_WP_TEST_MIX_ZERO;
    BEAL_WP_TEST_SCALE_RUN; BEAL_WP_TEST_MIX_RUN; BEAL_WP_TEST_MULTISET;
    BEAL_WP_TEST_SCALE_ADD; BEAL_WP_TEST_MIX_ADD]);;

let BEAL_WP_TEST_MIX_REFL = prove
 (`!(k:K ring) A x s.
        beal_wp_test k A x ==> beal_wp_test_mix k A (&1 - s) s x x x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `A:beal_env`; `&1 - s`; `s:real`;
                 `x:beal_wp_test`; `&1`; `&1`; `&1`]
    BEAL_WP_TEST_MIX_SCALE) THEN
  ASM_SMT_TAC[BEAL_WP_TEST_SCALE_ONE]);;

let BEAL_WP_TEST_MIX_PAD_LEFT = prove
 (`!(k:K ring) A x.
        beal_wp_test k A x
        ==> beal_wp_test_mix k A (&1) (&1) (beal_wp_test_scale (&0) x) x x`,
  ASM_SMT_TAC[BEAL_WP_TEST_MIX_SCALE; BEAL_WP_TEST_SCALE_ONE]);;

(* Rescaling a mix (i, j are real numbers) *)
let BEAL_WP_TEST_MIX_RESCALE = prove
 (`!(k:K ring) A a b x y z a' b' (i:real) (j:real).
        beal_wp_test_mix k A a b x y z /\ a = a' * i /\ b = b' * j
        ==> beal_wp_test_mix k A a' b' (beal_wp_test_scale i x)
              (beal_wp_test_scale j y) z`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `a:real = a' * i` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `b:real = b' * j` THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY (fun t -> SPEC_TAC(t,t))
   [`z:beal_wp_test`; `y:beal_wp_test`; `x:beal_wp_test`] THEN
  MATCH_MP_TAC(derive_strong_induction
   (BEAL_WP_TEST_MIX_RULES,BEAL_WP_TEST_MIX_INDUCT)) THEN
  ASM_SMT_TAC[BEAL_WP_TEST_SCALE_ZERO; BEAL_WP_TEST_MIX_ZERO;
    BEAL_WP_TEST_SCALE_RUN; BEAL_WP_TEST_MIX_RUN;
    BEAL_WP_TEST_MIX_TEST; BEAL_WP_TEST_MULTISET;
    BEAL_WP_TEST_SCALE_ADD; BEAL_WP_TEST_MIX_ADD]);;

(* ------------------------------------------------------------------------- *)
(* Interpolation of the readings and of the prices.                          *)
(* ------------------------------------------------------------------------- *)

(* The interpolation of the readings along a mix, under the window laws *)
let BEAL_WP_TEST_MIX_INTERP = prove
 (`!(k:K ring) v kappa (Z:beal_sm) A s x y z.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        beal_wp_test_mix k A (&1 - s) s x y z /\
        &0 <= s /\ s <= &1
        ==> beal_pc_read_interp (beal_sm_series Z) (\i. A) s
              (beal_wp_test_read k v kappa Z A x)
              (beal_wp_test_read k v kappa Z A y)
              (beal_wp_test_read k v kappa Z A z)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `a /\ b /\ c /\ d /\ e /\ f /\ g ==> h <=>
                    a /\ b /\ c /\ d /\ f /\ g ==> e ==> h`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  MAP_EVERY (fun t -> SPEC_TAC(t,t))
   [`z:beal_wp_test`; `y:beal_wp_test`; `x:beal_wp_test`] THEN
  MATCH_MP_TAC(derive_strong_induction
   (BEAL_WP_TEST_MIX_RULES,BEAL_WP_TEST_MIX_INDUCT)) THEN
  ASM_SIMP_TAC[BEAL_WP_TEST_MIX_TEST; BEAL_WP_TEST_ZERO;
    BEAL_PC_READ_INTERP_REFL; BEAL_WP_TEST_READ_RUN; BEAL_WP_CMD_INTERP_READ;
    BEAL_WP_TEST_READ_ADD; BEAL_PC_READ_INTERP_SUP; BEAL_WP_TEST_READ]);;

(* BEAL_WP_TEST_PRICE_AT_MIX with the window laws as a hypothesis (from      *)
(* BEAL_WP_TEST_MIX_INTERP and BEAL_WP_TEST_PRICE_AT_COST_INTERP)            *)
let BEAL_WP_TEST_PRICE_AT_MIX_OF_LAWS = prove
 (`!(k:K ring) b v kappa A s x y z.
        (!Z:beal_sm. beal_sm_scaled_model k v kappa Z
                     ==> beal_sm_window_laws k v kappa Z) /\
        beal_wp_test_price_at (:B) (:I) k b v kappa /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        &0 <= s /\ s <= &1 /\
        beal_wp_test_mix k A (&1 - s) s x y z
        ==> b A z <= (&1 - s) * b A x + s * b A y`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BEAL_WP_TEST_PRICE_AT_COST_INTERP THEN
  MAP_EVERY EXISTS_TAC [`k:K ring`; `v:K->bool`; `kappa:real`] THEN
  ASM_SIMP_TAC[BEAL_WP_TEST_MIX_TEST; BEAL_WP_TEST_MIX_INTERP]);;

(* The interpolation of the prices along a mix (uses the profile laws) *)
let BEAL_WP_TEST_PRICE_AT_MIX = prove
 (`!(k:K ring) b v kappa A s x y z.
        beal_wp_test_price_at (:B) (:I) k b v kappa /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        &0 <= s /\ s <= &1 /\
        beal_wp_test_mix k A (&1 - s) s x y z
        ==> b A z <= (&1 - s) * b A x + s * b A y`,
  ASM_SIMP_TAC[BEAL_WP_TEST_PRICE_AT_MIX_OF_LAWS; BEAL_PROFILES_LAWS]);;

let BEAL_WP_TEST_PRICE_AT_CONVEX_COST = prove
 (`!(k:K ring) b v kappa A (t:real->beal_wp_test).
        beal_wp_test_price_at (:B) (:I) k b v kappa /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        (!x y s. &0 <= s /\ s <= &1
                 ==> beal_wp_test_mix k A (&1 - s) s (t x) (t y)
                                      (t ((&1 - s) * x + s * y)))
        ==> (\x. b A (t x)) real_convex_on (:real)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[real_convex_on; IN_UNIV] THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `y:real`; `u:real`; `w:real`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `u = &1 - w` SUBST_ALL_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_WP_TEST_PRICE_AT_MIX]);;

let BEAL_WP_TEST_PRICE_AT_CONTINUOUS_COST = prove
 (`!(k:K ring) b v kappa A (t:real->beal_wp_test).
        beal_wp_test_price_at (:B) (:I) k b v kappa /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        (!x y s. &0 <= s /\ s <= &1
                 ==> beal_wp_test_mix k A (&1 - s) s (t x) (t y)
                                      (t ((&1 - s) * x + s * y)))
        ==> (\x. b A (t x)) real_continuous_on (:real)`,
  ASM_SMT_TAC[REAL_CONVEX_ON_CONTINUOUS; REAL_OPEN_UNIV;
    BEAL_WP_TEST_PRICE_AT_CONVEX_COST]);;

(* ------------------------------------------------------------------------- *)
(* Scaling a test by zero.                                                   *)
(* ------------------------------------------------------------------------- *)

(* The reading of a test scaled by zero is the least reading, under the      *)
(* window laws: for a test all of whose windows have the slope zero          *)
let BEAL_WP_TEST_READ_SCALE_ZERO_OF = prove
 (`!(k:K ring) v kappa (Z:beal_sm) A x.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        beal_wp_test k A x /\
        beal_wp_test_all (\w. beal_wp_win_slope k w v kappa = &0) x
        ==> beal_wp_test_read k v kappa Z A (beal_wp_test_scale (&0) x) =
            beal_pc_read_bot (beal_sm_series Z) (\i. A)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `a /\ b /\ c /\ d /\ e /\ f ==> g <=>
                    a /\ b /\ c /\ d ==> e ==> f ==> g`] THEN
  STRIP_TAC THEN SPEC_TAC(`x:beal_wp_test`,`x:beal_wp_test`) THEN
  MATCH_MP_TAC BEAL_WP_TEST_INDUCT2 THEN
  REWRITE_TAC[BEAL_WP_TEST_SCALE_ZERO; BEAL_WP_TEST_READ_ZERO] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[beal_wp_test_tap; BEAL_WP_TEST_SCALE_RUN; BEAL_WP_TEST_READ_TAP;
     BEAL_WP_TAP_READ_ZERO];
    ASM_SMT_TAC[BEAL_WP_TEST_ALL_WIN; beal_wp_test_win; BEAL_WP_TEST_SCALE_RUN;
      BEAL_WP_TEST_READ_WIN; BEAL_WP_WIN_READ_ZERO];
    ASM_SMT_TAC[BEAL_WP_TEST_ALL_ADD; BEAL_WP_TEST_MULTISET;
      BEAL_WP_TEST_SCALE_ADD; BEAL_WP_TEST_READ_ADD; BEAL_PC_READ_SUP_BOT;
      BEAL_PC_READ_BOT; beal_pc_envs; BEAL_SM_SERIES]]);;

(* for a pure test *)
let BEAL_WP_TEST_PURE_READ_SCALE_ZERO = prove
 (`!(k:K ring) v kappa (Z:beal_sm) A x.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        beal_wp_test k A x /\ beal_wp_test_pure k x
        ==> beal_wp_test_read k v kappa Z A (beal_wp_test_scale (&0) x) =
            beal_pc_read_bot (beal_sm_series Z) (\i. A)`,
  ASM_SMT_TAC[BEAL_WP_TEST_READ_SCALE_ZERO_OF; beal_wp_test_pure;
    beal_wp_test_all; BEAL_WP_WIN_SLOPE_ONE;
    BEAL_SM_NUMBER_FIELD; BEAL_SM_FIN_PLACE]);;

(* at the temperature 0 *)
let BEAL_WP_TEST_READ_SCALE_ZERO = prove
 (`!(k:K ring) v (Z:beal_sm) A x.
        beal_sm_scaled_model k v (&0) Z /\
        beal_sm_window_laws k v (&0) Z /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        beal_wp_test k A x
        ==> beal_wp_test_read k v (&0) Z A (beal_wp_test_scale (&0) x) =
            beal_pc_read_bot (beal_sm_series Z) (\i. A)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_WP_TEST_READ_SCALE_ZERO_OF THEN
  ASM_REWRITE_TAC[beal_wp_test_all; BEAL_WP_WIN_SLOPE_ZERO]);;

(* ------------------------------------------------------------------------- *)
(* The cold price of a system is positively sublinear on tops (the theorems  *)
(* use the profile laws).                                                    *)
(* ------------------------------------------------------------------------- *)

(* BEAL_WP_SYSTEM_C_SCALE_NONNEG with the window laws as a hypothesis (from  *)
(* BEAL_WP_TEST_PRICE_AT_COST_CONGR, BEAL_WP_TEST_READ_SCALE_ZERO,           *)
(* BEAL_WP_TEST_PRICE_AT_COST_ZERO, BEAL_WP_SYSTEM_C_SCALE)                  *)
let BEAL_WP_SYSTEM_C_SCALE_NONNEG_OF_LAWS = prove
 (`!(k:K ring) P A a x.
        (!Z:beal_sm.
            beal_sm_scaled_model k (beal_wp_system_v0 P) (&0) Z
            ==> beal_sm_window_laws k (beal_wp_system_v0 P) (&0) Z) /\
        beal_wp_system (:B) (:I) k P /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        &0 <= a /\ beal_wp_test k A x
        ==> beal_wp_system_c P A (beal_wp_test_scale a x) =
            a * beal_wp_system_c P A x`,
  ASM_SMT_TAC[BEAL_WP_SYSTEM_C_SCALE; BEAL_WP_SYSTEM_C_TRANSFER;
    BEAL_WP_TEST_PRICE_AT_COST_CONGR; BEAL_WP_TEST_ZERO; BEAL_WP_TEST_SCALE;
    BEAL_WP_TEST_READ_ZERO; BEAL_WP_TEST_READ_SCALE_ZERO;
    BEAL_WP_TEST_PRICE_AT_COST_ZERO]);;

let BEAL_WP_SYSTEM_C_SCALE_NONNEG = prove
 (`!(k:K ring) P A a x.
        beal_wp_system (:B) (:I) k P /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        &0 <= a /\ beal_wp_test k A x
        ==> beal_wp_system_c P A (beal_wp_test_scale a x) =
            a * beal_wp_system_c P A x`,
  ASM_SIMP_TAC[BEAL_WP_SYSTEM_C_SCALE_NONNEG_OF_LAWS; BEAL_PROFILES_LAWS]);;

(* Positive sublinearity on tops *)
let BEAL_WP_SYSTEM_C_MIX = prove
 (`!(k:K ring) P A a s x y z.
        beal_wp_system (:B) (:I) k P /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        &0 <= a /\ &0 <= s /\
        beal_wp_test_mix k A a s x y z
        ==> beal_wp_system_c P A z <=
            a * beal_wp_system_c P A x + s * beal_wp_system_c P A y`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_WP_TEST_MIX_TEST) THEN
  MP_TAC(ISPECL [`k:K ring`; `A:beal_env`; `a:real`; `s:real`;
                 `x:beal_wp_test`; `y:beal_wp_test`; `z:beal_wp_test`;
                 `&1 - &1 / &2`; `&1 / &2`; `&2 * a`; `&2 * s`]
    BEAL_WP_TEST_MIX_RESCALE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [REAL_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `beal_wp_system_c (P:beal_wp_system)`;
                 `beal_wp_system_v0 (P:beal_wp_system)`; `&0`; `A:beal_env`;
                 `&1 / &2`;
                 `beal_wp_test_scale (&2 * a) (x:beal_wp_test)`;
                 `beal_wp_test_scale (&2 * s) (y:beal_wp_test)`;
                 `z:beal_wp_test`]
    BEAL_WP_TEST_PRICE_AT_MIX) THEN
  ASM_SMT_TAC[BEAL_WP_SYSTEM_C_TRANSFER; BEAL_WP_SYSTEM_C_SCALE_NONNEG]);;

(* BEAL_WP_SYSTEM_C_ADD_SCALE_ZERO with the window laws as a hypothesis      *)
(* (from BEAL_WP_TEST_PRICE_AT_COST_CONGR, BEAL_WP_TEST_READ_ADD,            *)
(* BEAL_WP_TEST_READ_SCALE_ZERO)                                             *)
let BEAL_WP_SYSTEM_C_ADD_SCALE_ZERO_OF_LAWS = prove
 (`!(k:K ring) P A x y.
        (!Z:beal_sm.
            beal_sm_scaled_model k (beal_wp_system_v0 P) (&0) Z
            ==> beal_sm_window_laws k (beal_wp_system_v0 P) (&0) Z) /\
        beal_wp_system (:B) (:I) k P /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        beal_wp_test k A x /\ beal_wp_test k A y
        ==> beal_wp_system_c P A
              (beal_wp_test_add x (beal_wp_test_scale (&0) y)) =
            beal_wp_system_c P A x`,
  ASM_SMT_TAC[BEAL_WP_SYSTEM_C_TRANSFER; BEAL_WP_TEST_PRICE_AT_COST_CONGR;
    BEAL_WP_TEST_ADD; BEAL_WP_TEST_SCALE; BEAL_WP_TEST_READ_ADD;
    BEAL_WP_TEST_READ_SCALE_ZERO; BEAL_PC_READ_SUP_BOT; BEAL_WP_TEST_READ]);;

let BEAL_WP_SYSTEM_C_ADD_SCALE_ZERO = prove
 (`!(k:K ring) P A x y.
        beal_wp_system (:B) (:I) k P /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        beal_wp_test k A x /\ beal_wp_test k A y
        ==> beal_wp_system_c P A
              (beal_wp_test_add x (beal_wp_test_scale (&0) y)) =
            beal_wp_system_c P A x`,
  ASM_SIMP_TAC[BEAL_WP_SYSTEM_C_ADD_SCALE_ZERO_OF_LAWS; BEAL_PROFILES_LAWS]);;

type_invention_error := false;;
