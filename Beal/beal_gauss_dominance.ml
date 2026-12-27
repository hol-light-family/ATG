(* ========================================================================= *)
(* Stages of the trials: the stage of a trial at scale r (the ordinary price *)
(* of its backed body minus r times the base width) tends to its price;      *)
(* domination on integral constant tensors passes to the prices of trials;   *)
(* in a system with a core the cold price of a trial is homogeneous and      *)
(* dominates the laboratory prices, the prices and the stages are bounded on *)
(* the samples, and the means of the stages converge to the mean of the      *)
(* price (monotone convergence for regular means).                           *)
(*                                                                           *)
(*   beal_gauss_trial_stage ka nu tt a R r p w                               *)
(*                                    the stage of a trial at scale r        *)
(*   BEAL_GAUSS_TRIAL_TENDSTO_STAGE   the stage tends to the price           *)
(*   BEAL_GAUSS_DOMINATES_PRICE_LE    domination passes to the prices of     *)
(*                                    trials                                 *)
(*   BEAL_GAUSS_CORE_COLD_HOM         the cold price is homogeneous          *)
(*   BEAL_GAUSS_CORE_PRICE_LE         it dominates the laboratory prices     *)
(*   BEAL_GAUSS_CORE_BOUNDED_PRICE, _BOUNDED_STAGE                           *)
(*                                    the prices and the stages are bounded  *)
(*                                    on the samples                         *)
(*   BEAL_GAUSS_CORE_TENDSTO_STAGE    the means of the stages converge to    *)
(*                                    the mean of the price                  *)
(*                                                                           *)
(* Encoding (trials, their bodies and prices, the cold price:                *)
(* Beal/beal_gauss_trial.ml, Beal/beal_gauss_valid.ml; beal_gauss_core,      *)
(* beal_gauss_dominates: Beal/beal_gauss_core.ml; beal_gauss_bounded:        *)
(* Beal/beal_gauss_polynomial_formula.ml; beal_cone_body_backed,             *)
(* beal_cone_body_ord, beal_cone_rows_base: Beal/beal_cone_price.ml).        *)
(* - beal_gauss_trial_stage takes the field ka and the set nu first (as      *)
(*   beal_gauss_trial_body); the price p and the weights w are its last      *)
(*   arguments, so that beal_gauss_trial_stage ka nu tt a R r is a profile,  *)
(*   as beal_gauss_trial_price ka nu tt a. The carrier of the bodies is the  *)
(*   carrier of the trial (as in beal_gauss_trial_price).                    *)
(* - Rows R on X with the environment of the trial: beal_cone_rows R /\      *)
(*   beal_cone_rows_carrier R = X /\ beal_gauss_trial_env tt =               *)
(*   beal_cone_rows_env R.                                                   *)
(* - Convergence as r grows is (f ---> l) at_posinfinity (as in the cost     *)
(*   laws).                                                                  *)
(* - BEAL_GAUSS_DOMINATES_PRICE_LE: the two prices are on one field kb, as   *)
(*   in BEAL_GAUSS_DOMINATES_POLY_LE.                                        *)
(* - In a system with a core the places are v IN tr_arith_fin_place k and    *)
(*   the samples s IN beal_gauss_system_omega S v t; the weights w scaled    *)
(*   by g are \j. g * w j.                                                   *)
(* - The cost laws are theorems, not hypotheses: the proofs use              *)
(*   BEAL_CONE_COSTS_TENDSTO_COST of Beal/beal_cone.ml                       *)
(*   (BEAL_GAUSS_TRIAL_TENDSTO_STAGE), BEAL_GAUSS_TRIAL_TAPE_ORD, and        *)
(*   BEAL_CONE_COSTS_STAGE_ANTITONE of Beal/beal_cone_convexity_b.ml         *)
(*   (BEAL_GAUSS_CORE_TENDSTO_STAGE).                                        *)
(* - Typing hypotheses: FINITE nu, FINITE X, ~(X = {}), the trial, the       *)
(*   rows, price models and arenas, the system.                              *)
(* Inputs: Beal/beal_gauss_tensor_trials.ml (BEAL_GAUSS_TRIAL_TAPE_ORD,      *)
(* _TAPE_NE, _TAPE_INT), Beal/beal_gauss_polynomial_formula.ml               *)
(* (beal_gauss_bounded, BEAL_GAUSS_CORE_BDD_REAL), Beal/beal_gauss_mirror.ml *)
(* (BEAL_GAUSS_TRIAL_MIRROR; through it Beal/beal_gauss_scale.ml:            *)
(* BEAL_GAUSS_TRIAL_PRICE_SCALE), Beal/beal_cone_convexity.ml and            *)
(* Beal/beal_cone_convexity_b.ml (BEAL_CONE_COSTS_STAGE_ANTITONE),           *)
(* Beal/beal_cone.ml (the cost laws).                                        *)
(* Proofs: BEAL_GAUSS_TRIAL_TENDSTO_STAGE from BEAL_CONE_COSTS_TENDSTO_COST; *)
(* BEAL_GAUSS_DOMINATES_PRICE_LE from it, BEAL_GAUSS_TRIAL_TAPE_ORD,         *)
(* _TAPE_NE, _TAPE_INT and BEAL_GAUSS_DOMINATES_POLY_LE;                     *)
(* BEAL_GAUSS_CORE_COLD_HOM from BEAL_GAUSS_DOMINATES_PRICE_LE,              *)
(* BEAL_GAUSS_GOOD_SCALE, BEAL_GAUSS_TRIAL_PRICE_SCALE and                   *)
(* BEAL_GAUSS_CORE_HOM; BEAL_GAUSS_CORE_PRICE_LE from                        *)
(* BEAL_GAUSS_DOMINATES_PRICE_LE; BEAL_GAUSS_CORE_BOUNDED_PRICE from         *)
(* BEAL_GAUSS_CORE_PRICE_LE and BEAL_GAUSS_TRIAL_MIRROR.                     *)
(* Lemma: BEAL_GAUSS_DOMINANCE_STAGE_EQ (the stage at a sample as the real   *)
(* price of the tensor of the tape).                                         *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_gauss_tensor_trials.ml";;
needs "Beal/beal_gauss_polynomial_formula.ml";;
needs "Beal/beal_gauss_mirror.ml";;
needs "Beal/beal_cone_convexity.ml";;
needs "Beal/beal_cone.ml";;
needs "Beal/beal_cone_convexity_b.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The stage of a trial at scale r.                                          *)
(* ------------------------------------------------------------------------- *)

let beal_gauss_trial_stage = new_definition
 `beal_gauss_trial_stage (ka:A ring) (nu:idx->bool) (tt:beal_gtrial)
                         (a:beal_arena) (R:beal_rows) (r:real)
                         (p:beal_pmb) (w:idx->real) =
    beal_cone_body_ord p (beal_gauss_trial_carrier tt)
      (beal_cone_body_backed p (beal_gauss_trial_carrier tt)
         (beal_gauss_trial_body ka nu tt a p w) R r) -
    r * beal_cone_rows_base R`;;

(* The stage tends to the price (from BEAL_CONE_COSTS_TENDSTO_COST) *)
let BEAL_GAUSS_TRIAL_TENDSTO_STAGE = prove
 (`!(ka:A ring) nu X (tt:beal_gtrial) a R (p:beal_pmb) w.
        FINITE nu /\ FINITE X /\ ~(X = {}) /\ beal_gauss_trial ka nu X tt /\
        beal_cone_rows R /\ beal_cone_rows_carrier R = X /\
        beal_gauss_trial_env tt = beal_cone_rows_env R /\
        beal_cone_price_model p /\
        beal_gauss_arena ka (beal_cone_pm_ring p) a
        ==> ((\r. beal_gauss_trial_stage ka nu tt a R r p w) --->
             beal_gauss_trial_price ka nu tt a p w) at_posinfinity`,
  ASM_SIMP_TAC[beal_gauss_trial_stage; beal_gauss_trial_price;
    BEAL_GAUSS_TRIAL_CARRIER; BEAL_CONE_COSTS_TENDSTO_COST; BEAL_GAUSS_TRIAL_BODY;
    BEAL_GAUSS_TRIAL_BODY_SEP]);;

let BEAL_GAUSS_DOMINATES_PRICE_LE = prove
 (`!(ka:A ring) (kb:B ring) nu X (tt:beal_gtrial) a p b q w.
        FINITE nu /\ FINITE X /\ ~(X = {}) /\ beal_gauss_trial ka nu X tt /\
        beal_cone_price_model p /\ beal_cone_pm_ring p = kb /\
        beal_cone_price_model q /\ beal_cone_pm_ring q = kb /\
        beal_gauss_arena ka kb a /\ beal_gauss_arena ka kb b /\
        beal_gauss_dominates ka a p b q /\
        beal_gauss_good ka a p /\ beal_gauss_good ka b q
        ==> beal_gauss_trial_price ka nu tt b q w <=
            beal_gauss_trial_price ka nu tt a p w`,
  REPEAT STRIP_TAC THEN
  X_CHOOSE_THEN `R:beal_rows` (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM))
   (SPEC `beal_gauss_trial_env (tt:beal_gtrial)` BEAL_CONE_ENV_ROWS_EXISTS) THEN
  SUBGOAL_THEN `beal_cone_rows_carrier R = X` ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_ROWS_ENV; BEAL_GAUSS_TRIAL_ENV];
    ALL_TAC] THEN
  SUBGOAL_THEN `field (ka:A ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_gauss_arena]; ALL_TAC] THEN
  MATCH_MP_TAC(ISPEC `at_posinfinity` REALLIM_LE) THEN
  MAP_EVERY EXISTS_TAC
   [`\r. beal_gauss_trial_stage (ka:A ring) nu (tt:beal_gtrial) b R r
           (q:beal_pmb) w`;
    `\r. beal_gauss_trial_stage (ka:A ring) nu (tt:beal_gtrial) a R r
           (p:beal_pmb) w`] THEN
  REWRITE_TAC[TRIVIAL_LIMIT_AT_POSINFINITY] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_GAUSS_TRIAL_TENDSTO_STAGE];
    ASM_SIMP_TAC[BEAL_GAUSS_TRIAL_TENDSTO_STAGE];
    MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `r:real` THEN
    REWRITE_TAC[beal_gauss_trial_stage] THEN
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP BEAL_GAUSS_TRIAL_CARRIER) THEN
    MATCH_MP_TAC(REAL_ARITH `x <= y ==> x - c <= y - c`) THEN
    ASM_SIMP_TAC[BEAL_GAUSS_TRIAL_TAPE_ORD] THEN
    MATCH_MP_TAC BEAL_GAUSS_DOMINATES_POLY_LE THEN
    EXISTS_TAC `kb:B ring` THEN ASM_REWRITE_TAC[]] THEN
  ASM_SMT_TAC[beal_cone_fam_lay; beal_cone_fam_idx; BEAL_GAUSS_TRIAL_TAPE_NE;
    BEAL_GAUSS_TRIAL_TAPE_INT]);;

(* ------------------------------------------------------------------------- *)
(* Trials in a system with a core.                                           *)
(* ------------------------------------------------------------------------- *)

let BEAL_GAUSS_CORE_COLD_HOM = prove
 (`!(k:K ring) (ka:A ring) i (S:beal_gsys) nu X (tt:beal_gtrial) w g.
        beal_gauss_system k ka i S /\ beal_gauss_core k ka i S /\
        FINITE nu /\ FINITE X /\ ~(X = {}) /\ beal_gauss_trial ka nu X tt /\
        &0 < g
        ==> beal_gauss_system_cold_price ka nu S (beal_gauss_trial_scale tt g)
                                         (\j. g * w j) =
            g * beal_gauss_system_cold_price ka nu S tt w`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_gauss_system_cold_price] THEN
  ABBREV_TAC `a = beal_gauss_system_arena (S:beal_gsys)` THEN
  ABBREV_TAC `p = beal_gauss_system_cold (S:beal_gsys)` THEN
  SUBGOAL_THEN
   `beal_cone_price_model (p:beal_pmb) /\
    beal_gauss_arena (ka:A ring) (beal_cone_pm_ring p) (a:beal_arena) /\
    beal_gauss_good ka a p`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_gauss_system_ring; BEAL_GAUSS_SYSTEM_COLD;
     BEAL_GAUSS_SYSTEM_ARENA; BEAL_GAUSS_CORE_COLD_GOOD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_gauss_trial_price ka nu (tt:beal_gtrial) a (p:beal_pmb) w =
    beal_gauss_trial_price ka nu tt (beal_gauss_arena_scale a g)
                           (beal_cone_pm_scale p g) w`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_LE_ANTISYM] THEN CONJ_TAC THEN
    MATCH_MP_TAC BEAL_GAUSS_DOMINATES_PRICE_LE THEN
    MAP_EVERY EXISTS_TAC
     [`beal_cone_pm_ring (p:beal_pmb)`; `X:idx->bool`] THEN
    ASM_SIMP_TAC[BEAL_CONE_PM_SCALE_RING; BEAL_CONE_PM_SCALE;
      BEAL_GAUSS_ARENA_SCALE; BEAL_GAUSS_GOOD_SCALE; beal_gauss_dominates;
      BEAL_GAUSS_ARENA_SCALE_EMB] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_EQ_IMP_LE THENL
     [CONV_TAC SYM_CONV; ALL_TAC] THEN
    MAP_EVERY EXPAND_TAC ["a"; "p"] THEN
    ASM_SMT_TAC[BEAL_GAUSS_CORE_HOM];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_GAUSS_TRIAL_PRICE_SCALE) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN DISCH_THEN SUBST1_TAC THEN
  UNDISCH_TAC `&0 < g` THEN CONV_TAC REAL_FIELD);;

(* The cold price dominates the laboratory prices (from                      *)
(* BEAL_GAUSS_DOMINATES_PRICE_LE)                                            *)
let BEAL_GAUSS_CORE_PRICE_LE = prove
 (`!(k:K ring) (ka:A ring) i (S:beal_gsys) nu X (tt:beal_gtrial) w v t s.
        beal_gauss_system k ka i S /\ beal_gauss_core k ka i S /\
        FINITE nu /\ FINITE X /\ ~(X = {}) /\ beal_gauss_trial ka nu X tt /\
        v IN tr_arith_fin_place k /\ s IN beal_gauss_system_omega S v t
        ==> beal_gauss_trial_price ka nu tt (beal_gauss_system_arena S)
                                   (beal_gauss_system_lab S v t s) w <=
            beal_gauss_system_cold_price ka nu S tt w`,
  ASM_SMT_TAC[beal_gauss_system_cold_price; BEAL_GAUSS_DOMINATES_PRICE_LE;
    BEAL_GAUSS_SYSTEM_LAB; beal_gauss_system_ring; BEAL_GAUSS_SYSTEM_COLD;
    BEAL_GAUSS_SYSTEM_ARENA; BEAL_GAUSS_CORE_DOM; BEAL_GAUSS_CORE_COLD_GOOD;
    BEAL_GAUSS_CORE_GOOD]);;

let BEAL_GAUSS_CORE_BOUNDED_PRICE = prove
 (`!(k:K ring) (ka:A ring) i (S:beal_gsys) nu X (tt:beal_gtrial).
        beal_gauss_system k ka i S /\ beal_gauss_core k ka i S /\
        FINITE nu /\ FINITE X /\ ~(X = {}) /\ beal_gauss_trial ka nu X tt
        ==> beal_gauss_bounded k S
              (beal_gauss_trial_price ka nu tt (beal_gauss_system_arena S))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_gauss_bounded] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_MEAN_BDD_OF_INTERVAL THEN
  MAP_EVERY EXISTS_TAC
   [`--(beal_gauss_system_cold_price ka nu (S:beal_gsys)
          (beal_gauss_trial_scale (tt:beal_gtrial) (-- &1)) w)`;
    `beal_gauss_system_cold_price ka nu (S:beal_gsys) (tt:beal_gtrial) w`] THEN
  CONJ_TAC THEN X_GEN_TAC `s:W` THEN DISCH_TAC THEN REWRITE_TAC[] THENL
   [TRANS_TAC REAL_LE_TRANS
     `--(beal_gauss_trial_price ka nu
           (beal_gauss_trial_scale (tt:beal_gtrial) (-- &1))
           (beal_gauss_system_arena (S:beal_gsys))
           (beal_gauss_system_lab S v t s) w)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[REAL_LE_NEG2] THEN MATCH_MP_TAC BEAL_GAUSS_CORE_PRICE_LE THEN
      MAP_EVERY EXISTS_TAC [`k:K ring`; `i:K->A`; `X:idx->bool`] THEN
      ASM_SIMP_TAC[BEAL_GAUSS_TRIAL_SCALE];
      MATCH_MP_TAC BEAL_GAUSS_TRIAL_MIRROR THEN EXISTS_TAC `X:idx->bool` THEN
      ASM_SMT_TAC[BEAL_GAUSS_SYSTEM_LAB; BEAL_GAUSS_SYSTEM_ARENA]];
    ASM_SIMP_TAC[BEAL_GAUSS_CORE_PRICE_LE]]);;

(* At a sample of a system the stage of a trial is the real price of the     *)
(* polynomial tensor of the tape minus r times the base (by                  *)
(* BEAL_GAUSS_TRIAL_TAPE_ORD)                                                *)
let BEAL_GAUSS_DOMINANCE_STAGE_EQ = prove
 (`!(k:K ring) (ka:A ring) i (S:beal_gsys) nu X (tt:beal_gtrial) R r w v t
    (s:W).
        beal_gauss_system k ka i S /\
        FINITE nu /\ FINITE X /\ beal_gauss_trial ka nu X tt /\
        beal_cone_rows R /\ beal_cone_rows_carrier R = X /\
        v IN tr_arith_fin_place k /\ s IN beal_gauss_system_omega S v t
        ==> beal_gauss_trial_stage ka nu tt (beal_gauss_system_arena S) R r
              (beal_gauss_system_lab S v t s) w =
            rh_flex_price_real
              (beal_cone_pm_price (beal_gauss_system_lab S v t s))
              (beal_cone_fam_lay (beal_gauss_trial_tape ka nu tt R r))
              (\x. beal_gauss_arena_eval ka (beal_gauss_system_ring S) nu
                     (beal_gauss_system_arena S) w
                     (beal_cone_fam_total (poly_ring ka nu) X
                        (beal_gauss_trial_tape ka nu tt R r) x)) -
            r * beal_cone_rows_base R`,
  ASM_SIMP_TAC[beal_gauss_trial_stage; BEAL_GAUSS_TRIAL_CARRIER;
    BEAL_GAUSS_SYSTEM_LAB; BEAL_GAUSS_TRIAL_TAPE_ORD; BEAL_GAUSS_SYSTEM_ARENA;
    beal_gauss_poly]);;

let BEAL_GAUSS_CORE_BOUNDED_STAGE = prove
 (`!(k:K ring) (ka:A ring) i (S:beal_gsys) nu X (tt:beal_gtrial) R r.
        beal_gauss_system k ka i S /\ beal_gauss_core k ka i S /\
        FINITE nu /\ FINITE X /\ beal_gauss_trial ka nu X tt /\
        beal_cone_rows R /\ beal_cone_rows_carrier R = X
        ==> beal_gauss_bounded k S
              (beal_gauss_trial_stage ka nu tt (beal_gauss_system_arena S)
                                      R r)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_gauss_bounded] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_MEAN_BDD_CONGR THEN
  EXISTS_TAC
   `\s:W. (\s. rh_flex_price_real
              (beal_cone_pm_price (beal_gauss_system_lab (S:beal_gsys) v t s))
              (beal_cone_fam_lay (beal_gauss_trial_tape (ka:A ring) nu tt R r))
              (\x. beal_gauss_arena_eval ka (beal_gauss_system_ring S) nu
                     (beal_gauss_system_arena S) w
                     (beal_cone_fam_total (poly_ring ka nu) X
                        (beal_gauss_trial_tape ka nu tt R r) x))) s -
          (\s. r * beal_cone_rows_base R) s` THEN
  ASM_SIMP_TAC[BEAL_GAUSS_DOMINANCE_STAGE_EQ; BEAL_MEAN_BDD_SUB;
    BEAL_MEAN_BDD_CONST; BEAL_GAUSS_CORE_BDD_REAL; beal_gauss_arena_eval;
    POLY_EXTEND]);;

(* The means of the stages converge to the mean of the price                 *)
let BEAL_GAUSS_CORE_TENDSTO_STAGE = prove
 (`!(k:K ring) (ka:A ring) i (S:beal_gsys) nu X (tt:beal_gtrial) R w v t.
        beal_gauss_system k ka i S /\ beal_gauss_core k ka i S /\
        FINITE nu /\ FINITE X /\ ~(X = {}) /\ beal_gauss_trial ka nu X tt /\
        beal_cone_rows R /\ beal_cone_rows_carrier R = X /\
        beal_gauss_trial_env tt = beal_cone_rows_env R /\
        v IN tr_arith_fin_place k
        ==> ((\r. beal_gauss_system_mean S v t
                    (\s. beal_gauss_trial_stage ka nu tt
                           (beal_gauss_system_arena S) R r
                           (beal_gauss_system_lab S v t s) w)) --->
             beal_gauss_system_mean S v t
               (\s. beal_gauss_trial_price ka nu tt
                      (beal_gauss_system_arena S)
                      (beal_gauss_system_lab S v t s) w)) at_posinfinity`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_GAUSS_CORE_REGULAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `top:(W)topology` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [beal_mean_regular]) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `r:real` THEN MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
    EXISTS_TAC
     `\s:W. rh_flex_price_real
              (beal_cone_pm_price (beal_gauss_system_lab (S:beal_gsys) v t s))
              (beal_cone_fam_lay (beal_gauss_trial_tape (ka:A ring) nu tt R r))
              (\x. beal_gauss_arena_eval ka (beal_gauss_system_ring S) nu
                     (beal_gauss_system_arena S) w
                     (beal_cone_fam_total (poly_ring ka nu) X
                        (beal_gauss_trial_tape ka nu tt R r) x)) -
            r * beal_cone_rows_base R` THEN
    ASM_SIMP_TAC[BEAL_GAUSS_DOMINANCE_STAGE_EQ; CONTINUOUS_MAP_REAL_SUB;
      CONTINUOUS_MAP_REAL_CONST; beal_gauss_arena_eval; POLY_EXTEND];
    ASM_SMT_TAC[beal_gauss_trial_stage; BEAL_GAUSS_TRIAL_CARRIER;
      BEAL_CONE_COSTS_STAGE_ANTITONE; BEAL_GAUSS_TRIAL_BODY;
      BEAL_GAUSS_TRIAL_BODY_SEP; BEAL_GAUSS_SYSTEM_LAB; BEAL_GAUSS_SYSTEM_ARENA];
    MP_TAC(SPEC_ALL BEAL_GAUSS_CORE_BOUNDED_PRICE) THEN
    ASM_SMT_TAC[beal_gauss_bounded];
    ASM_SMT_TAC[BEAL_GAUSS_TRIAL_TENDSTO_STAGE; BEAL_GAUSS_SYSTEM_LAB;
      BEAL_GAUSS_SYSTEM_ARENA]]);;

type_invention_error := false;;
