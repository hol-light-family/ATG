(* ========================================================================= *)
(* Dropping denominators (strip) at the price of a premium, and the          *)
(* recession inequalities of a pricing system: a warm price is at most the   *)
(* cold price plus the premium, and warm prices are subadditive against the  *)
(* cold price along a mix with weights 1, 1.                                 *)
(*                                                                           *)
(*   beal_wp_win_strip k w           the window with denominator 1 and no    *)
(*                                   requested discount                      *)
(*   beal_wp_cmd_strip k c           the command with its window stripped    *)
(*   beal_wp_cmd_premium k v kappa c the premium of a command                *)
(*   beal_wp_test_strip k x          the test with its commands stripped     *)
(*   beal_wp_test_premium k v kappa x   the sum of the premiums of the       *)
(*                                   commands of x                           *)
(* Theorems: BEAL_WP_WIN_STRIP_CLAUSES; BEAL_WP_TEST_STRIP_RUN, _PURE_STRIP, *)
(* _PREMIUM_RUN, BEAL_WP_TEST_MIX_PREMIUM, BEAL_WP_TEST_READ_STRIP,          *)
(* _READ_UB_STRIP; BEAL_WP_EXTRAPOLATE; BEAL_WP_SYSTEM_C_STRIP,              *)
(* _DOM_PREMIUM, _RECESSION, _RECESSION_SCALE, _RECESSION_ADD.               *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - beal_wp_win_strip k w is the tuple (cut, x, ring_1 k, &0): it takes the *)
(*   field k (for the denominator 1), and so do beal_wp_cmd_strip and        *)
(*   beal_wp_test_strip. That the result is a window is the typing statement *)
(*   BEAL_WP_WIN_STRIP (it needs number_field k: 1 is not 0).                *)
(* - beal_wp_cmd_strip and beal_wp_cmd_premium are defined by cases on the   *)
(*   command type; beal_wp_test_strip is beal_wp_multiset_map and            *)
(*   beal_wp_test_premium is beal_wp_multiset_sum                            *)
(*   (Beal/beal_window_price_support_multiset.ml), as beal_wp_test_pull and  *)
(*   beal_wp_test_fee are; their additivity is the statements                *)
(*   BEAL_WP_TEST_STRIP_ZERO, _STRIP_ADD, _PREMIUM_ZERO, _PREMIUM_ADD.       *)
(* - beal_pc_read_ub is used as                                              *)
(*   beal_pc_read_ub (beal_sm_series Z) (\i. A) (reading of x) S d; a        *)
(*   constant d is \i. c.                                                    *)
(* - The window laws are the hypothesis beal_sm_window_laws k v kappa Z      *)
(*   (BEAL_WP_TEST_READ_UB_STRIP only). A pricing system is P with the       *)
(*   hypothesis beal_wp_system (:B) (:I) k P; v and kappa come with          *)
(*   v IN tr_arith_fin_place k /\ &0 < kappa.                                *)
(* - The profile laws (Beal/beal_profile_existence.ml) are used by           *)
(*   BEAL_WP_SYSTEM_DOM_PREMIUM, _RECESSION, _RECESSION_SCALE,               *)
(*   _RECESSION_ADD; BEAL_WP_SYSTEM_C_STRIP is proved without them. They     *)
(*   enter directly in BEAL_WP_SYSTEM_DOM_PREMIUM (from its form             *)
(*   BEAL_WP_SYSTEM_DOM_PREMIUM_OF_LAWS, which has the window laws as a      *)
(*   hypothesis, with BEAL_PROFILES_LAWS) and in                             *)
(*   BEAL_WP_SYSTEM_RECESSION_ADD (the window laws of the laboratories for   *)
(*   BEAL_WP_TEST_PURE_READ_SCALE_ZERO).                                     *)
(* - BEAL_WP_TEST_PURE_STRIP holds for every multiset x                      *)
(*   (beal_wp_multiset x).                                                   *)
(* Lemmas: BEAL_WP_WIN_STRIP, BEAL_WP_CMD_STRIP, BEAL_WP_TEST_STRIP          *)
(* (typing), BEAL_WP_TEST_STRIP_ZERO, _STRIP_ADD, BEAL_WP_TEST_PREMIUM_ZERO, *)
(* _PREMIUM_ADD (additivity), BEAL_WP_SYSTEM_DOM_PREMIUM_OF_LAWS,            *)
(* BEAL_WP_RECESSION_SMALL (an inequality that holds up to t * c for all     *)
(* 0 < t <= 1 holds).                                                        *)
(* Inputs: Beal/beal_window_price_mix.ml (beal_wp_test_mix,                  *)
(* BEAL_WP_TEST_PRICE_AT_MIX, BEAL_WP_SYSTEM_C_MIX, _C_SCALE_NONNEG,         *)
(* _C_ADD_SCALE_ZERO, BEAL_WP_TEST_PURE_READ_SCALE_ZERO; through it          *)
(* Beal/beal_window_price_price.ml, Beal/beal_window_price_system.ml and     *)
(* Beal/beal_window_price_local.ml: BEAL_WP_WIN_READ_UB_EXCESS for           *)
(* BEAL_WP_TEST_READ_UB_STRIP), Beal/beal_profile_existence.ml (the profile  *)
(* laws).                                                                    *)
(* Proof notes. BEAL_WP_TEST_READ_UB_STRIP: BEAL_WP_TEST_INDUCT2; a window   *)
(* by BEAL_WP_WIN_READ_UB_EXCESS at h' = h, s' = &0, a = &0, b = the slope   *)
(* (nonnegative by BEAL_SM_VAL_GLOB and the integrality of d; the reading of *)
(* the stripped window has the slope &0 by BEAL_WP_WIN_SLOPE_ONE), a tap by  *)
(* BEAL_PC_READ_UB_REFL, sums by BEAL_PC_READ_UB_SUP.                        *)
(* BEAL_WP_SYSTEM_RECESSION: for 0 < t <= 1 take r from BEAL_WP_EXTRAPOLATE; *)
(* BEAL_WP_SYSTEM_DOM_PREMIUM at r, BEAL_WP_SYSTEM_C_MIX with weights &1 and *)
(* inv t, BEAL_WP_TEST_MIX_PREMIUM, BEAL_WP_TEST_PRICE_AT_MIX for the warm   *)
(* price (BEAL_WP_SYSTEM_W_TRANSFER); this gives                             *)
(* W z <= (&1 - t) * W x + C y + t * c for all such t, hence the claim by    *)
(* BEAL_WP_RECESSION_SMALL (no limit t -> 0 is taken).                       *)
(* BEAL_WP_SYSTEM_RECESSION_ADD: BEAL_WP_TEST_PRICE_AT_COST_CONGR with       *)
(* BEAL_WP_TEST_PURE_READ_SCALE_ZERO, then BEAL_WP_TEST_PRICE_AT_MIX for C.  *)
(* Arithmetic priority: real. No natural-number binder in the file.          *)
(* ========================================================================= *)
(* Pruned for this repository: 27 of the 29 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_window_price_mix.ml";;
needs "Beal/beal_profile_existence.ml";;     (* the profile laws *)
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Dropping denominators.                                                    *)
(* ------------------------------------------------------------------------- *)

(* The window with denominator 1 and no requested discount *)
let beal_wp_win_strip = new_definition
 `beal_wp_win_strip (k:K ring) (w:beal_wp_win) =
    ((beal_wp_win_cut w,beal_wp_win_x w,ring_1 k,&0):beal_wp_win)`;;

(* The components of a stripped window *)
let BEAL_WP_WIN_STRIP_CLAUSES = prove
 (`!(k:K ring) w.
        beal_wp_win_cut (beal_wp_win_strip k w) = beal_wp_win_cut w /\
        beal_wp_win_x (beal_wp_win_strip k w) = beal_wp_win_x w /\
        beal_wp_win_d (beal_wp_win_strip k w) = ring_1 k /\
        beal_wp_win_tau (beal_wp_win_strip k w) = &0`,
  REWRITE_TAC[beal_wp_win_strip; beal_wp_win_cut; beal_wp_win_x;
              beal_wp_win_d; beal_wp_win_tau]);;

(* Typing of beal_wp_win_strip *)
let BEAL_WP_WIN_STRIP = prove
 (`!(k:K ring) A w.
        number_field k /\ beal_wp_win k A w
        ==> beal_wp_win k A (beal_wp_win_strip k w)`,
  ASM_SMT_TAC[beal_wp_win; BEAL_WP_WIN_STRIP_CLAUSES; FIELD_NONTRIVIAL;
    NUMBER_FIELD_IMP_FIELD; RING_1; ring_of_integers;
    SUBRING_GENERATED]);;

let beal_wp_cmd_strip = define
 `(!(k:K ring) t.
        beal_wp_cmd_strip k (Beal_wp_cmd_tap t) = Beal_wp_cmd_tap t) /\
  (!(k:K ring) w D.
        beal_wp_cmd_strip k (Beal_wp_cmd_win w D) =
        Beal_wp_cmd_win (beal_wp_win_strip k w) D)`;;

(* Typing of beal_wp_cmd_strip *)
let BEAL_WP_CMD_STRIP = prove
 (`!(k:K ring) A c.
        number_field k /\ beal_wp_cmd k A c
        ==> beal_wp_cmd k A (beal_wp_cmd_strip k c)`,
  ASM_SMT_TAC[BEAL_WP_CMD_INDUCT; beal_wp_cmd;
    beal_wp_cmd_strip; BEAL_WP_WIN_STRIP]);;

(* The premium of a command *)
let beal_wp_cmd_premium = define
 `(!(k:K ring) v kappa t.
        beal_wp_cmd_premium k v kappa (Beal_wp_cmd_tap t) = &0) /\
  (!(k:K ring) v kappa w D.
        beal_wp_cmd_premium k v kappa (Beal_wp_cmd_win w D) =
        beal_cone_sector_mass (beal_cut_j (beal_wp_win_cut w)) *
        (beal_wp_win_slope k w v kappa * beal_band_width D))`;;

(* Stripping a test (an additive map) *)
let beal_wp_test_strip = new_definition
 `beal_wp_test_strip (k:K ring) (t:beal_wp_test) =
    (beal_wp_multiset_map (\p. beal_wp_cmd_strip k (FST p),SND p) t
     :beal_wp_test)`;;

(* The premium of a test (an additive map into the reals) *)
let beal_wp_test_premium = new_definition
 `beal_wp_test_premium (k:K ring) (v:K->bool) (kappa:real)
                       (t:beal_wp_test) =
    beal_wp_multiset_sum (\p. beal_wp_cmd_premium k v kappa (FST p)) t`;;

(* Typing of beal_wp_test_strip *)
let BEAL_WP_TEST_STRIP = prove
 (`!(k:K ring) A t.
        number_field k /\ beal_wp_test k A t
        ==> beal_wp_test k A (beal_wp_test_strip k t)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_wp_test; beal_wp_test_strip] THEN
  ASM_SMT_TAC[BEAL_WP_MULTISET_MAP; BEAL_WP_MULTISET_MEM_MAP;
    BEAL_WP_CMD_STRIP]);;

(* beal_wp_test_strip and beal_wp_test_premium are additive *)
let BEAL_WP_TEST_STRIP_ZERO = prove
 (`!k:K ring. beal_wp_test_strip k beal_wp_test_zero = beal_wp_test_zero`,
  REWRITE_TAC[beal_wp_test_strip; beal_wp_test_zero;
              BEAL_WP_MULTISET_MAP_ZERO]);;

let BEAL_WP_TEST_STRIP_ADD = prove
 (`!(k:K ring) t t'.
        beal_wp_multiset t /\ beal_wp_multiset t'
        ==> beal_wp_test_strip k (beal_wp_test_add t t') =
            beal_wp_test_add (beal_wp_test_strip k t)
                             (beal_wp_test_strip k t')`,
  SIMP_TAC[beal_wp_test_strip; beal_wp_test_add; BEAL_WP_MULTISET_MAP_ADD]);;

let BEAL_WP_TEST_PREMIUM_ZERO = prove
 (`!(k:K ring) v kappa. beal_wp_test_premium k v kappa beal_wp_test_zero = &0`,
  REWRITE_TAC[beal_wp_test_premium; beal_wp_test_zero;
              BEAL_WP_MULTISET_SUM_ZERO]);;

let BEAL_WP_TEST_PREMIUM_ADD = prove
 (`!(k:K ring) v kappa t t'.
        beal_wp_multiset t /\ beal_wp_multiset t'
        ==> beal_wp_test_premium k v kappa (beal_wp_test_add t t') =
            beal_wp_test_premium k v kappa t +
            beal_wp_test_premium k v kappa t'`,
  SIMP_TAC[beal_wp_test_premium; beal_wp_test_add; BEAL_WP_MULTISET_SUM_ADD]);;

let BEAL_WP_TEST_STRIP_RUN = prove
 (`!(k:K ring) c h.
        beal_wp_test_strip k (beal_wp_test_run c h) =
        beal_wp_test_run (beal_wp_cmd_strip k c) h`,
  REWRITE_TAC[beal_wp_test_strip; beal_wp_test_run;
              BEAL_WP_MULTISET_MAP_SING]);;

let BEAL_WP_TEST_PURE_STRIP = prove
 (`!(k:K ring) x.
        beal_wp_multiset x ==> beal_wp_test_pure k (beal_wp_test_strip k x)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[beal_wp_test_pure; beal_wp_test_all; beal_wp_test_strip;
    BEAL_WP_MULTISET_MEM_MAP; EXISTS_PAIR_THM; PAIR_EQ] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  ASM_SMT_TAC[BEAL_WP_CMD_INDUCT; beal_wp_cmd_strip; BEAL_WP_WIN_STRIP_CLAUSES]);;

let BEAL_WP_TEST_PREMIUM_RUN = prove
 (`!(k:K ring) v kappa c h.
        beal_wp_test_premium k v kappa (beal_wp_test_run c h) =
        beal_wp_cmd_premium k v kappa c`,
  REWRITE_TAC[beal_wp_test_premium; beal_wp_test_run;
              BEAL_WP_MULTISET_SUM_SING]);;

let BEAL_WP_TEST_MIX_PREMIUM = prove
 (`!(k:K ring) A a b x y z v kappa.
        beal_wp_test_mix k A a b x y z
        ==> beal_wp_test_premium k v kappa z =
            beal_wp_test_premium k v kappa x`,
  REPEAT GEN_TAC THEN
  MAP_EVERY (fun t -> SPEC_TAC(t,t))
   [`z:beal_wp_test`; `y:beal_wp_test`; `x:beal_wp_test`] THEN
  MATCH_MP_TAC(derive_strong_induction
   (BEAL_WP_TEST_MIX_RULES,BEAL_WP_TEST_MIX_INDUCT)) THEN
  ASM_SMT_TAC[BEAL_WP_TEST_PREMIUM_RUN; BEAL_WP_TEST_MIX_TEST;
    BEAL_WP_TEST_MULTISET; BEAL_WP_TEST_PREMIUM_ADD]);;

(* At kappa = &0 stripping does not change the reading *)
let BEAL_WP_TEST_READ_STRIP = prove
 (`!(k:K ring) v (Z:beal_sm) A x.
        beal_sm_scaled_model k v (&0) Z /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        beal_wp_test k A x
        ==> beal_wp_test_read k v (&0) Z A (beal_wp_test_strip k x) =
            beal_wp_test_read k v (&0) Z A x`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `a /\ b /\ c /\ d ==> e <=> a /\ b /\ c ==> d ==> e`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_NUMBER_FIELD) THEN
  SPEC_TAC(`x:beal_wp_test`,`x:beal_wp_test`) THEN
  MATCH_MP_TAC BEAL_WP_TEST_INDUCT2 THEN
  REWRITE_TAC[BEAL_WP_TEST_STRIP_ZERO] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[beal_wp_test_tap; BEAL_WP_TEST_STRIP_RUN; beal_wp_cmd_strip];
    MAP_EVERY X_GEN_TAC [`w:beal_wp_win`; `D:beal_band`; `h:real`] THEN
    DISCH_TAC THEN
    REWRITE_TAC[beal_wp_test_win; BEAL_WP_TEST_STRIP_RUN;
                beal_wp_cmd_strip] THEN
    REWRITE_TAC[GSYM beal_wp_test_win] THEN
    ASM_SIMP_TAC[BEAL_WP_TEST_READ_WIN; BEAL_WP_WIN_STRIP] THEN
    REWRITE_TAC[BEAL_WP_WIN_SLOPE_ZERO; beal_wp_win_read;
                BEAL_WP_WIN_STRIP_CLAUSES];
    ASM_SMT_TAC[BEAL_WP_TEST_MULTISET; BEAL_WP_TEST_STRIP_ADD;
      BEAL_WP_TEST_READ_ADD]]);;

(* With the window laws as a hypothesis *)
let BEAL_WP_TEST_READ_UB_STRIP = prove
 (`!(k:K ring) v kappa (Z:beal_sm) A x.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        beal_wp_test k A x
        ==> beal_pc_read_ub (beal_sm_series Z) (\i. A)
              (beal_wp_test_read k v kappa Z A x)
              (beal_wp_test_read k v kappa Z A (beal_wp_test_strip k x))
              (\i. beal_wp_test_premium k v kappa x)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT
   `a /\ b /\ c /\ d /\ e ==> f <=> a /\ b /\ c /\ d ==> e ==> f`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_FIN_PLACE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  SPEC_TAC(`x:beal_wp_test`,`x:beal_wp_test`) THEN
  MATCH_MP_TAC BEAL_WP_TEST_INDUCT2 THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[BEAL_WP_TEST_STRIP_ZERO; BEAL_WP_TEST_PREMIUM_ZERO;
                BEAL_PC_READ_UB_REFL];
    ASM_SIMP_TAC[beal_wp_test_tap; BEAL_WP_TEST_STRIP_RUN; beal_wp_cmd_strip;
      BEAL_WP_TEST_PREMIUM_RUN; beal_wp_cmd_premium; BEAL_PC_READ_UB_REFL];
    MAP_EVERY X_GEN_TAC [`w:beal_wp_win`; `D:beal_band`; `h:real`] THEN
    DISCH_TAC THEN
    REWRITE_TAC[beal_wp_test_win; BEAL_WP_TEST_STRIP_RUN; beal_wp_cmd_strip;
                BEAL_WP_TEST_PREMIUM_RUN; beal_wp_cmd_premium] THEN
    REWRITE_TAC[GSYM beal_wp_test_win] THEN
    ASM_SIMP_TAC[BEAL_WP_TEST_READ_WIN; BEAL_WP_WIN_STRIP] THEN
    ASM_SIMP_TAC[BEAL_WP_WIN_SLOPE_ONE; BEAL_WP_WIN_STRIP_CLAUSES] THEN
    SUBGOAL_THEN
     `beal_wp_win_read (Z:beal_sm) A (beal_wp_win_strip (k:K ring) w) D h
                       (&0) =
      beal_wp_win_read Z A w D h (&0)`
    SUBST1_TAC THENL
     [REWRITE_TAC[beal_wp_win_read; BEAL_WP_WIN_STRIP_CLAUSES]; ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= beal_wp_win_slope (k:K ring) w v kappa`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[beal_wp_win_slope; BEAL_SM_VAL_NONNEG; BEAL_SM_VAL_GLOB;
        BEAL_WP_WIN_D_INTEGER; BEAL_WP_WIN_NE];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`;
                   `A:beal_env`; `w:beal_wp_win`; `D:beal_band`; `h:real`;
                   `beal_wp_win_slope (k:K ring) w v kappa`; `h:real`; `&0`;
                   `&0`; `beal_wp_win_slope (k:K ring) w v kappa`]
      BEAL_WP_WIN_READ_UB_EXCESS) THEN
    ASM_REWRITE_TAC[REAL_MUL_RZERO; REAL_ADD_LID] THEN
    ASM_SMT_TAC[REAL_LE_DIV; BEAL_BAND_MEM_POS];
    ASM_SIMP_TAC[BEAL_WP_TEST_MULTISET; BEAL_WP_TEST_STRIP_ADD;
      BEAL_WP_TEST_PREMIUM_ADD; BEAL_WP_TEST_READ_ADD; BEAL_PC_READ_UB_SUP;
      BEAL_WP_TEST_READ; BEAL_WP_TEST_STRIP]]);;

(* ------------------------------------------------------------------------- *)
(* Recession.                                                                *)
(* ------------------------------------------------------------------------- *)

let BEAL_WP_EXTRAPOLATE = prove
 (`!(k:K ring) A x y z t.
        beal_wp_test_mix k A (&1) (&1) x y z /\ &0 < t
        ==> ?r. beal_wp_test_mix k A (&1 - t) t x r z /\
                beal_wp_test_mix k A (&1) (inv t) x y r`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  MAP_EVERY (fun t -> SPEC_TAC(t,t))
   [`z:beal_wp_test`; `y:beal_wp_test`; `x:beal_wp_test`] THEN
  MATCH_MP_TAC BEAL_WP_TEST_MIX_INDUCT THEN REPEAT CONJ_TAC THENL
   [EXISTS_TAC `beal_wp_test_zero:beal_wp_test` THEN
    REWRITE_TAC[BEAL_WP_TEST_MIX_ZERO];
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN
    EXISTS_TAC `beal_wp_test_run (c:(K)beal_wp_cmd) (&1 * h + inv t * h')` THEN
    CONJ_TAC THEN MATCH_MP_TAC BEAL_WP_TEST_MIX_RUN THEN
    ASM_SIMP_TAC[REAL_LE_REFL; REAL_FIELD `&0 < t ==> (&1 - t) * h + t * (&1 * h +
      inv t * h') = &1 * h + &1 * h'`];
    ASM_SMT_TAC[BEAL_WP_TEST_MIX_ADD]]);;

(* The cold price of a stripped test (without the profile laws) *)
let BEAL_WP_SYSTEM_C_STRIP = prove
 (`!(k:K ring) P A x.
        beal_wp_system (:B) (:I) k P /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        beal_wp_test k A x
        ==> beal_wp_system_c P A (beal_wp_test_strip k x) =
            beal_wp_system_c P A x`,
  ASM_SMT_TAC[BEAL_WP_SYSTEM_C_TRANSFER; BEAL_WP_SYSTEM_NUMBER_FIELD;
    BEAL_WP_TEST_PRICE_AT_COST_CONGR; BEAL_WP_TEST_STRIP;
    BEAL_WP_TEST_READ_STRIP]);;

(* BEAL_WP_SYSTEM_DOM_PREMIUM with the window laws as a hypothesis (from     *)
(* BEAL_WP_TEST_PRICE_AT_COST_LE_OF_UB, BEAL_WP_TEST_READ_UB_STRIP,          *)
(* BEAL_WP_SYSTEM_DOM, BEAL_WP_TEST_PURE_STRIP, BEAL_WP_SYSTEM_C_STRIP)      *)
let BEAL_WP_SYSTEM_DOM_PREMIUM_OF_LAWS = prove
 (`!(k:K ring) P A v kappa x.
        (!Z:beal_sm. beal_sm_scaled_model k v kappa Z
                     ==> beal_sm_window_laws k v kappa Z) /\
        beal_wp_system (:B) (:I) k P /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        v IN tr_arith_fin_place k /\ &0 < kappa /\
        beal_wp_test k A x
        ==> beal_wp_system_w P v kappa A x <=
            beal_wp_system_c P A x + beal_wp_test_premium k v kappa x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_SYSTEM_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_TEST_MULTISET) THEN
  MP_TAC(ISPECL [`k:K ring`;
                 `beal_wp_system_w (P:beal_wp_system) v kappa`;
                 `v:K->bool`; `kappa:real`; `A:beal_env`; `x:beal_wp_test`;
                 `beal_wp_test_strip (k:K ring) x`;
                 `beal_wp_test_premium (k:K ring) v kappa x`]
    BEAL_WP_TEST_PRICE_AT_COST_LE_OF_UB) THEN
  ASM_SMT_TAC[BEAL_WP_TEST_STRIP; BEAL_WP_TEST_READ_UB_STRIP; BEAL_WP_SYSTEM_DOM;
    BEAL_WP_SYSTEM_C_STRIP; BEAL_WP_TEST_PURE_STRIP; BEAL_WP_SYSTEM_W_TRANSFER]);;

(* Uses the profile laws *)
let BEAL_WP_SYSTEM_DOM_PREMIUM = prove
 (`!(k:K ring) P A v kappa x.
        beal_wp_system (:B) (:I) k P /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        v IN tr_arith_fin_place k /\ &0 < kappa /\
        beal_wp_test k A x
        ==> beal_wp_system_w P v kappa A x <=
            beal_wp_system_c P A x + beal_wp_test_premium k v kappa x`,
  ASM_SMT_TAC[BEAL_WP_SYSTEM_DOM_PREMIUM_OF_LAWS; BEAL_PROFILES_LAWS]);;

(* An inequality that holds up to t * c for all 0 < t <= 1 holds *)
let BEAL_WP_RECESSION_SMALL = prove
 (`!wz wx cy c.
        (!t. &0 < t /\ t <= &1 ==> wz <= (&1 - t) * wx + cy + t * c)
        ==> wz <= wx + cy`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `&1`) THEN
  REWRITE_TAC[REAL_LT_01; REAL_LE_REFL] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < c - wx` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(wz - wx - cy) / (&2 * (c - wx))`) THEN
  SUBGOAL_THEN
   `(wz - wx - cy) / (&2 * (c - wx)) * (c - wx) = (wz - wx - cy) / &2`
  MP_TAC THENL
   [UNDISCH_TAC `&0 < c - wx` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LT_DIV; REAL_LE_LDIV_EQ]);;

let BEAL_WP_SYSTEM_RECESSION = prove
 (`!(k:K ring) P A v kappa x y z.
        beal_wp_system (:B) (:I) k P /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        v IN tr_arith_fin_place k /\ &0 < kappa /\
        beal_wp_test_mix k A (&1) (&1) x y z
        ==> beal_wp_system_w P v kappa A z <=
            beal_wp_system_w P v kappa A x + beal_wp_system_c P A y`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BEAL_WP_RECESSION_SMALL THEN
  EXISTS_TAC `beal_wp_system_c (P:beal_wp_system) A x +
              beal_wp_test_premium (k:K ring) v kappa x` THEN
  X_GEN_TAC `t:real` THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_WP_EXTRAPOLATE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:beal_wp_test` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `beal_wp_test (k:K ring) A r` ASSUME_TAC THENL
   [ASM_MESON_TAC[BEAL_WP_TEST_MIX_TEST]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_WP_SYSTEM_W_TRANSFER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `beal_wp_system_w (P:beal_wp_system) v kappa`;
                 `v:K->bool`; `kappa:real`; `A:beal_env`; `t:real`;
                 `x:beal_wp_test`; `r:beal_wp_test`; `z:beal_wp_test`]
    BEAL_WP_TEST_PRICE_AT_MIX) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
  MP_TAC(ISPECL [`k:K ring`; `P:beal_wp_system`; `A:beal_env`; `v:K->bool`;
                 `kappa:real`; `r:beal_wp_test`] BEAL_WP_SYSTEM_DOM_PREMIUM) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:K ring`; `P:beal_wp_system`; `A:beal_env`; `&1`; `inv t`;
                 `x:beal_wp_test`; `y:beal_wp_test`; `r:beal_wp_test`]
    BEAL_WP_SYSTEM_C_MIX) THEN
  ASM_SIMP_TAC[REAL_POS; REAL_LE_INV_EQ; REAL_LT_IMP_LE] THEN
  MP_TAC(ISPECL [`k:K ring`; `A:beal_env`; `&1`; `inv t`; `x:beal_wp_test`;
                 `y:beal_wp_test`; `r:beal_wp_test`; `v:K->bool`; `kappa:real`]
    BEAL_WP_TEST_MIX_PREMIUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `t * beal_wp_system_w (P:beal_wp_system) v kappa A r <=
    t * (&1 * beal_wp_system_c P A x + inv t * beal_wp_system_c P A y +
         beal_wp_test_premium (k:K ring) v kappa x)`
  MP_TAC THENL
   [ASM_SMT_TAC[REAL_LE_LMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `t * inv t * beal_wp_system_c (P:beal_wp_system) A y =
                beal_wp_system_c P A y`
  MP_TAC THENL
   [ASM_SIMP_TAC[REAL_MUL_ASSOC; REAL_MUL_RINV; REAL_LT_IMP_NZ; REAL_MUL_LID];
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let BEAL_WP_SYSTEM_RECESSION_SCALE = prove
 (`!(k:K ring) P A v kappa s t.
        beal_wp_system (:B) (:I) k P /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        v IN tr_arith_fin_place k /\ &0 < kappa /\
        s <= &1 /\ beal_wp_test k A t
        ==> beal_wp_system_w P v kappa A t <=
            beal_wp_system_w P v kappa A (beal_wp_test_scale s t) +
            (&1 - s) * beal_wp_system_c P A t`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `P:beal_wp_system`; `A:beal_env`; `&1 - s`;
                 `t:beal_wp_test`] BEAL_WP_SYSTEM_C_SCALE_NONNEG) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC BEAL_WP_SYSTEM_RECESSION THEN EXISTS_TAC `k:K ring` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:K ring`; `A:beal_env`; `&1`; `&1`; `t:beal_wp_test`;
                 `s:real`; `&1 - s`; `&1`] BEAL_WP_TEST_MIX_SCALE) THEN
  ASM_SMT_TAC[BEAL_WP_TEST_SCALE_ONE]);;

(* Retain smaller tops on one part of the test (e.g. markers); only purity   *)
(* is needed on the other part                                               *)
let BEAL_WP_SYSTEM_RECESSION_ADD = prove
 (`!(k:K ring) P A v kappa s t m.
        beal_wp_system (:B) (:I) k P /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        v IN tr_arith_fin_place k /\ &0 < kappa /\
        &0 <= s /\ s <= &1 /\
        beal_wp_test k A t /\ beal_wp_test_pure k t /\
        beal_wp_test k A m
        ==> beal_wp_system_w P v kappa A (beal_wp_test_add t m) <=
            beal_wp_system_w P v kappa A (beal_wp_test_scale s m) +
            (&1 - s) * beal_wp_system_c P A (beal_wp_test_add t m) +
            s * beal_wp_system_c P A t`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_SYSTEM_NUMBER_FIELD) THEN
  SUBGOAL_THEN
   `beal_wp_test_mix (k:K ring) A (&1) (&1)
      (beal_wp_test_add (beal_wp_test_scale (&0) t) (beal_wp_test_scale s m))
      (beal_wp_test_add t (beal_wp_test_scale (&1 - s) m))
      (beal_wp_test_add t m)`
   (MP_TAC o SPECL [`P:beal_wp_system`; `v:K->bool`; `kappa:real`] o
    MATCH_MP (ONCE_REWRITE_RULE
     [TAUT `a /\ b /\ c /\ d /\ e /\ f ==> g <=>
            f ==> a /\ b /\ c /\ d /\ e ==> g`]
     BEAL_WP_SYSTEM_RECESSION)) THENL
   [MATCH_MP_TAC BEAL_WP_TEST_MIX_ADD THEN
    ASM_SIMP_TAC[BEAL_WP_TEST_MIX_PAD_LEFT] THEN
    MP_TAC(ISPECL [`k:K ring`; `A:beal_env`; `&1`; `&1`; `m:beal_wp_test`;
                   `s:real`; `&1 - s`; `&1`] BEAL_WP_TEST_MIX_SCALE) THEN
    ASM_SMT_TAC[BEAL_WP_TEST_SCALE_ONE];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `beal_wp_system_w (P:beal_wp_system) v kappa A
      (beal_wp_test_add (beal_wp_test_scale (&0) t) (beal_wp_test_scale s m)) =
    beal_wp_system_w P v kappa A (beal_wp_test_scale s m)`
  SUBST1_TAC THENL
   [MP_TAC(SPEC_ALL BEAL_WP_SYSTEM_W_TRANSFER) THEN
    ASM_SMT_TAC[BEAL_WP_TEST_PRICE_AT_COST_CONGR; BEAL_WP_TEST_ADD;
      BEAL_WP_TEST_SCALE; BEAL_WP_TEST_READ_ADD;
      BEAL_WP_TEST_PURE_READ_SCALE_ZERO; BEAL_PROFILES_LAWS; BEAL_PC_READ_BOT_SUP;
      BEAL_WP_TEST_READ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_wp_system_c (P:beal_wp_system) A
      (beal_wp_test_add t (beal_wp_test_scale (&1 - s) m)) <=
    (&1 - s) * beal_wp_system_c P A (beal_wp_test_add t m) +
    s * beal_wp_system_c P A t`
  MP_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  ASM_SIMP_TAC[GSYM BEAL_WP_SYSTEM_C_ADD_SCALE_ZERO] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_SYSTEM_C_TRANSFER) THEN
  MATCH_MP_TAC BEAL_WP_TEST_PRICE_AT_MIX THEN
  MAP_EVERY EXISTS_TAC
   [`k:K ring`; `beal_wp_system_v0 (P:beal_wp_system)`; `&0`] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC BEAL_WP_TEST_MIX_ADD THEN
  ASM_SIMP_TAC[BEAL_WP_TEST_MIX_REFL] THEN
  MP_TAC(ISPECL [`k:K ring`; `A:beal_env`; `&1 - s`; `s:real`;
                 `m:beal_wp_test`; `&1`; `&0`; `&1 - s`]
    BEAL_WP_TEST_MIX_SCALE) THEN
  ASM_SMT_TAC[BEAL_WP_TEST_SCALE_ONE]);;

type_invention_error := false;;
