(* ========================================================================= *)
(* The price of the trial of a rig is the charge of the rig; the bid of a    *)
(* rig over an arena and a price, its cold bid, drop and debit in a Gauss    *)
(* system, and the empirical inequality for a rig in a valid system (the     *)
(* product formula step with the torus bounds of                             *)
(* Beal/beal_power_price_torus.ml).                                          *)
(*                                                                           *)
(*   beal_pp_rig_bid ka S iota R a p w     the bid: the price of the trial   *)
(*                                         of the rig without penalties      *)
(*   beal_pp_rig_cold ka S iota R P w      the cold bid: the bid over the    *)
(*                                         arena and the cold price of P     *)
(*   beal_pp_rig_drop ka S iota R P w f    the drop: the cold bid minus the  *)
(*                                         cold price of the trial with the  *)
(*                                         penalties f                       *)
(*   beal_pp_rig_debit k ka S iota R P V t w f                               *)
(*                                         the debit: the sum over the       *)
(*                                         places v of V of the weight of v  *)
(*                                         times the mean of the loss of     *)
(*                                         the trial                         *)
(* Theorems: BEAL_PP_CHARGES_MONO; BEAL_PP_RIG_LEG_EQ, _PRICE_EQ (the price  *)
(* of the trial of a rig is the charge of the rig), _BID_EQ (the bid is the  *)
(* cost of the rig), _PRICE_LE (the price with monotone penalties is at      *)
(* most the bid); BEAL_PP_RIG_COLD_EQ (the cold bid is the cold price of     *)
(* the trial at the weights beal_pp_extend w (\s n. &0); used by             *)
(* BEAL_PP_RIG_COLD_SCALE and in Beal/beal_power_price_zoom.ml,              *)
(* Beal/beal_power_price_loss.ml), _COLD_SCALE; BEAL_PP_RIG_DEBIT_TRANSFER,  *)
(* BEAL_PP_RIG_ESTIMATE, BEAL_PP_RIG_EMPIRICAL (the empirical inequality).   *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Rigs and their trials: Beal/beal_power_price_power_sensors.ml,          *)
(*   Beal/beal_power_price_cost.ml, Beal/beal_power_price_trial.ml,          *)
(*   Beal/beal_power_price_torus.ml. The variables of the trial of a rig     *)
(*   are beal_pp_var X S iota; in the definitions X is                       *)
(*   beal_pp_rig_carrier R, in the statements the X of beal_pp_rig.          *)
(* - The Gauss system is P:beal_gsys (the Gauss files call a system S,       *)
(*   which is the set of the sensors here) over e:K->A, with                 *)
(*   beal_gauss_system k ka e P; that it is valid is                         *)
(*   beal_gauss_system_valid k ka e P (Beal/beal_gauss_valid.ml). A set V    *)
(*   of finite places is a finite subset of tr_arith_fin_place k and the     *)
(*   weight of v is tr_arith_place_weight k (INR v).                         *)
(* - That the arena a is generic for p is beal_gauss_arena_generic a p,      *)
(*   with the typing beal_cone_price_model p and                             *)
(*   beal_gauss_arena ka (beal_cone_pm_ring p) a (which contains field ka).  *)
(* - That f s is monotone is written out:                                    *)
(*   !m n. m <= n ==> f s m <= f s n; the weights scaled by g are            *)
(*   \s i. g * w s i; no penalties is \s n. &0.                              *)
(* - The expectation over the complex embeddings of k is the sum over        *)
(*   complex_embeddings k divided by its cardinal; rho as in                 *)
(*   Beal/beal_power_price_torus.ml.                                         *)
(* - BEAL_PP_RIG_PRICE_LE, _DEBIT_TRANSFER and _EMPIRICAL depend on the      *)
(*   cost laws: the file needs Beal/beal_cone.ml and                         *)
(*   Beal/beal_cone_costs_b.ml (BEAL_CONE_COSTS_COST_MONO, which the proof   *)
(*   of BEAL_PP_RIG_PRICE_LE applies).                                       *)
(* - BEAL_PP_RIG_ESTIMATE: the index set is a finite nonempty set J:I->bool. *)
(* - The hypotheses on the penalties are for the sensors s IN S.             *)
(* Inputs: Beal/beal_gauss_valid.ml (beal_gauss_trial_price,                 *)
(* beal_gauss_system_cold_price, beal_gauss_system_loss,                     *)
(* beal_gauss_system_valid), Beal/beal_power_price_cost.ml,                  *)
(* Beal/beal_power_price_torus.ml, Beal/beal_cone_costs.ml, and for the      *)
(* cost laws Beal/beal_cone.ml with Beal/beal_cone_costs_b.ml.               *)
(* Lemmas: BEAL_PP_BODY_SUM_MONO (sums of bodies                             *)
(* are monotone), BEAL_PP_LEG_SERIES_LE (the series leg with nonnegative     *)
(* penalties lies in the series leg without penalties),                      *)
(* BEAL_PP_RIG_BODY_LE (the same for the body of a rig).                     *)
(* Proofs: BEAL_PP_RIG_LEG_EQ compares the two spans by                      *)
(* BEAL_CONE_LEG_SPAN_AGREE (the codes Ixn j of the trial against the        *)
(* numbers j of the series) after BEAL_CONE_LEG_GEN_RESCALE; no reindexing   *)
(* lemma is needed.                                                          *)
(* Arithmetic priority: real; natural number variables are annotated.        *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_gauss_valid.ml";;
needs "Beal/beal_power_price_cost.ml";;
needs "Beal/beal_power_price_torus.ml";;
needs "Beal/beal_cone_costs.ml";;
needs "Beal/beal_cone.ml";;
needs "Beal/beal_cone_costs_b.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* The charges are monotone (from BEAL_PP_PEN_MONO) *)
let BEAL_PP_CHARGES_MONO = prove
 (`!m alpha b eps s.
        &0 < b /\ &0 <= eps
        ==> !(k:num) (l:num).
                k <= l
                ==> beal_pp_charges m alpha b eps s k <=
                    beal_pp_charges m alpha b eps s l`,
  ASM_SMT_TAC[beal_pp_charges; REAL_LE_LMUL; BEAL_PP_PEN_MONO]);;

(* ------------------------------------------------------------------------- *)
(* A rig on a finite nonempty X, an arena a generic for a price p.           *)
(* ------------------------------------------------------------------------- *)

let beal_pp_rig_bid = new_definition
 `beal_pp_rig_bid (ka:A ring) (S:idx->bool) (iota:idx->idx->bool)
                  (R:beal_prig) (a:beal_arena) (p:beal_pmb)
                  (w:idx->idx->real) =
    beal_gauss_trial_price ka (beal_pp_var (beal_pp_rig_carrier R) S iota)
      (beal_pp_rig_trial ka S iota R) a p
      (beal_pp_extend w (\s (n:num). &0))`;;

let BEAL_PP_RIG_LEG_EQ = prove
 (`!(ka:A ring) X S iota (R:beal_prig) (a:beal_arena) (p:beal_pmb) w f s.
        beal_pp_rig ka X S iota R /\
        FINITE X /\ ~(X = {}) /\ FINITE S /\ (!t. t IN S ==> FINITE (iota t)) /\
        beal_cone_price_model p /\
        beal_gauss_arena ka (beal_cone_pm_ring p) a /\
        beal_gauss_arena_generic a p /\
        s IN S /\ f s 0 = &0
        ==> beal_gauss_trial_leg ka (beal_pp_var X S iota)
              (beal_pp_rig_trial ka S iota R) a p (beal_pp_extend w f) s =
            beal_pp_rig_leg iota R p (beal_gauss_arena_emb a)
              (beal_pp_vars X S iota a w) s (f s)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PP_RIG_CARRIER) THEN
  ASM_REWRITE_TAC[beal_gauss_trial_leg; beal_pp_rig_leg;
    BEAL_PP_RIG_TRIAL_CLAUSES] THEN
  ABBREV_TAC `kb = beal_cone_pm_ring (p:beal_pmb)` THEN
  ABBREV_TAC
   `sig = beal_pp_rig_signal (kb:B ring) iota (R:beal_prig)
            (beal_gauss_arena_emb (a:beal_arena))
            (beal_pp_vars X S iota a w) s` THEN
  ABBREV_TAC
   `mk = \j:num. beal_pp_mark (kb:B ring)
                  (beal_gauss_arena_x (beal_pp_var X S iota) (a:beal_arena)
                     (beal_pp_extend w f)) s j` THEN
  SUBGOAL_THEN `!x:idx. (sig:idx->B) x IN ring_carrier kb` ASSUME_TAC THENL
   [EXPAND_TAC "sig" THEN REWRITE_TAC[BEAL_PP_RIG_SIGNAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!j:num. (mk:num->B) j IN ring_carrier kb /\
            beal_cone_pm_av (p:beal_pmb) (mk j) = exp(--(f (s:idx) j))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_pp_mark; RING_1; BEAL_GAUSS_ARENA_X; BEAL_PP_RIG_AV_MARK];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`p:beal_pmb`; `X:idx->bool`;
    `beal_cone_leg_series (p:beal_pmb) X (sig:idx->B) ((f:idx->num->real) s)`;
    `{j:num | j < CARD (X:idx->bool)}`;
    `\j:num. beal_cone_pm_scl (p:beal_pmb) ((f:idx->num->real) s j)`;
    `mk:num->B`;
    `\(j:num) (x:idx). ring_pow (kb:B ring) ((sig:idx->B) x) j`]
   BEAL_CONE_LEG_GEN_RESCALE) THEN
  ASM_SIMP_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_CONE_PM_AV_SCL; RING_POW] THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[BEAL_CONE_LEG_SERIES];
      ASM_SMT_TAC[BEAL_CONE_PM_SCL];
      MP_TAC(ISPECL
       [`p:beal_pmb`; `X:idx->bool`; `sig:idx->B`; `(f:idx->num->real) s`]
       BEAL_CONE_LEG_GEN_SERIES_CARD) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[beal_cone_leg_gen] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC BEAL_CONE_LEG_SPAN_AGREE THEN
  REWRITE_TAC[FORALL_IN_GSPEC; EXISTS_IN_GSPEC; TR_BASIC_IN_IXNUMS] THEN
  ASM_SMT_TAC[BEAL_PP_RIG_TRIAL_EVAL_GAUSS]);;

let BEAL_PP_RIG_PRICE_EQ = prove
 (`!(ka:A ring) X S iota (R:beal_prig) (a:beal_arena) (p:beal_pmb) w f.
        beal_pp_rig ka X S iota R /\
        FINITE X /\ ~(X = {}) /\ FINITE S /\ (!t. t IN S ==> FINITE (iota t)) /\
        beal_cone_price_model p /\
        beal_gauss_arena ka (beal_cone_pm_ring p) a /\
        beal_gauss_arena_generic a p /\
        (!s. s IN S ==> f s 0 = &0)
        ==> beal_gauss_trial_price ka (beal_pp_var X S iota)
              (beal_pp_rig_trial ka S iota R) a p (beal_pp_extend w f) =
            beal_pp_rig_charge S iota R p (beal_gauss_arena_emb a)
              (beal_pp_vars X S iota a w) f`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_gauss_trial_price; beal_pp_rig_charge;
              beal_gauss_trial_body; beal_pp_rig_body;
              BEAL_PP_RIG_TRIAL_CLAUSES] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_SMT_TAC[beal_cone_body_sum; beal_cone_body_monoid; BEAL_CONE_CSUM_EQ;
    BEAL_CONE_BODY_MONOID; BEAL_PP_RIG_LEG_EQ]);;

(* The bid is the cost of the rig (from BEAL_PP_RIG_PRICE_EQ) *)
let BEAL_PP_RIG_BID_EQ = prove
 (`!(ka:A ring) X S iota (R:beal_prig) (a:beal_arena) (p:beal_pmb) w.
        beal_pp_rig ka X S iota R /\
        FINITE X /\ ~(X = {}) /\ FINITE S /\ (!t. t IN S ==> FINITE (iota t)) /\
        beal_cone_price_model p /\
        beal_gauss_arena ka (beal_cone_pm_ring p) a /\
        beal_gauss_arena_generic a p
        ==> beal_pp_rig_bid ka S iota R a p w =
            beal_pp_rig_cost S iota R p (beal_gauss_arena_emb a)
              (beal_pp_vars X S iota a w)`,
  ASM_SMT_TAC[beal_pp_rig_bid; beal_pp_rig_cost; BEAL_PP_RIG_CARRIER;
    BEAL_PP_RIG_PRICE_EQ]);;

let BEAL_PP_BODY_SUM_MONO = prove
 (`!(L:beal_pm) X (J:B->bool) b c.
        beal_cone_price_model L /\ FINITE J /\
        (!j. j IN J
             ==> beal_cone_body L X (b j) /\ beal_cone_body L X (c j) /\
                 b j SUBSET c j)
        ==> beal_cone_body_sum L X J b SUBSET beal_cone_body_sum L X J c`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `beal_cone_price_model (L:beal_pm)` THEN
  ASM_REWRITE_TAC[IMP_CONJ] THEN
  SPEC_TAC(`J:B->bool`,`J:B->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC[BEAL_CONE_BODY_SUM_CLAUSES; SUBSET_REFL; FORALL_IN_INSERT;
    BEAL_CONE_SEPARATION_ADD_MONO2; BEAL_CONE_BODY_SUM]);;

let BEAL_PP_LEG_SERIES_LE = prove
 (`!(L:beal_pm) X sg pen.
        beal_cone_price_model L /\ FINITE X /\
        (!x. x IN X ==> sg x IN ring_carrier (beal_cone_pm_ring L)) /\
        pen 0 = &0 /\ (!n:num. &0 <= pen n)
        ==> beal_cone_leg_series L X sg pen SUBSET
            beal_cone_leg_series L X sg (\n:num. &0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_cone_leg (L:beal_pm) X (beal_cone_leg_series L X sg (\n:num. &0))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_CONE_LEG_SERIES THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:beal_pm`; `X:idx->bool`;
    `beal_cone_leg_series (L:beal_pm) X sg pen`;
    `beal_cone_leg_series (L:beal_pm) X sg (\n:num. &0)`;
    `{j:num | j < CARD (X:idx->bool)}`;
    `\(j:num) (x:idx). ring_mul (beal_cone_pm_ring (L:beal_pm))
                        (beal_cone_pm_scl L (pen j))
                        (ring_pow (beal_cone_pm_ring L) (sg x) j)`]
   BEAL_CONE_LEG_GEN_LE) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[BEAL_CONE_LEG_GEN_SERIES_CARD] THEN
  X_GEN_TAC `j:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_CONE_PM_SHRINK_SCL THEN MAP_EVERY EXISTS_TAC [`X:idx->bool`;
    `&0`] THEN
  ASM_SIMP_TAC[RING_POW; BEAL_CONE_LEG_SUBMODULE] THEN
  ASM_SMT_TAC[BEAL_CONE_LEG_GEN_MEM; BEAL_CONE_LEG_GEN_SERIES_CARD]);;

let BEAL_PP_RIG_BODY_LE = prove
 (`!(ka:A ring) X S iota (R:beal_prig) (p:beal_pmb) (e:A->B) z f.
        beal_pp_rig ka X S iota R /\ FINITE X /\ FINITE S /\
        beal_cone_price_model p /\
        (!s. s IN S ==> f s 0 = &0 /\ !n:num. &0 <= f s n)
        ==> beal_pp_rig_body S iota R p e z f SUBSET
            beal_pp_rig_body S iota R p e z (\s (n:num). &0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_pp_rig_body] THEN
  ASM_SMT_TAC[BEAL_PP_RIG_CARRIER; BEAL_PP_RIG_TAP; BEAL_PP_RIG_LEG;
    BEAL_CONE_SEPARATION_ADD_MONO2; BEAL_CONE_BODY_VIEW; BEAL_CONE_BODY_SUM;
    BEAL_CONE_LEG_AT_SITE; BEAL_PP_BODY_SUM_MONO; BEAL_CONE_LEG_AT_SITE_MONO;
    beal_pp_rig_leg; BEAL_PP_LEG_SERIES_LE; BEAL_PP_RIG_SIGNAL]);;

(* The price with monotone penalties is at most the bid (the cost laws) *)
let BEAL_PP_RIG_PRICE_LE = prove
 (`!(ka:A ring) X S iota (R:beal_prig) (a:beal_arena) (p:beal_pmb) w f.
        beal_pp_rig ka X S iota R /\
        FINITE X /\ ~(X = {}) /\ FINITE S /\ (!t. t IN S ==> FINITE (iota t)) /\
        beal_cone_price_model p /\
        beal_gauss_arena ka (beal_cone_pm_ring p) a /\
        beal_gauss_arena_generic a p /\
        (!s. s IN S ==> f s 0 = &0) /\
        (!s. s IN S ==> !(m:num) (n:num). m <= n ==> f s m <= f s n)
        ==> beal_gauss_trial_price ka (beal_pp_var X S iota)
              (beal_pp_rig_trial ka S iota R) a p (beal_pp_extend w f) <=
            beal_pp_rig_bid ka S iota R a p w`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_PP_RIG_BID_EQ; BEAL_PP_RIG_PRICE_EQ; beal_pp_rig_cost;
    beal_pp_rig_charge] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP BEAL_PP_RIG_CARRIER) THEN
  MATCH_MP_TAC BEAL_CONE_COSTS_COST_MONO THEN ASM_SMT_TAC[BEAL_PP_RIG_BODY;
    BEAL_PP_RIG_ENV; BEAL_PP_RIG_SEP_BODY; BEAL_PP_RIG_BODY_LE]);;

(* ------------------------------------------------------------------------- *)
(* A rig in a Gauss system.                                                  *)
(* ------------------------------------------------------------------------- *)

let beal_pp_rig_cold = new_definition
 `beal_pp_rig_cold (ka:A ring) (S:idx->bool) (iota:idx->idx->bool)
                   (R:beal_prig) (P:beal_gsys) (w:idx->idx->real) =
    beal_pp_rig_bid ka S iota R (beal_gauss_system_arena P)
                    (beal_gauss_system_cold P) w`;;

(* The cold bid is the cold price of the trial at the weights                *)
(* beal_pp_extend w (\s n. &0)                                               *)
let BEAL_PP_RIG_COLD_EQ = prove
 (`!(ka:A ring) S iota (R:beal_prig) (P:beal_gsys) w.
        beal_pp_rig_cold ka S iota R P w =
        beal_gauss_system_cold_price ka
          (beal_pp_var (beal_pp_rig_carrier R) S iota) P
          (beal_pp_rig_trial ka S iota R)
          (beal_pp_extend w (\s (n:num). &0))`,
  REWRITE_TAC[beal_pp_rig_cold; beal_pp_rig_bid;
              beal_gauss_system_cold_price]);;

(* From BEAL_GAUSS_SYSTEM_VALID_HOM and BEAL_PP_RIG_TRIAL *)
let BEAL_PP_RIG_COLD_SCALE = prove
 (`!(k:K ring) (ka:A ring) e (P:beal_gsys) X S iota (R:beal_prig) w g.
        beal_gauss_system k ka e P /\ beal_gauss_system_valid k ka e P /\
        beal_pp_rig ka X S iota R /\
        FINITE X /\ ~(X = {}) /\ FINITE S /\ (!s. s IN S ==> FINITE (iota s)) /\
        &0 < g
        ==> beal_pp_rig_cold ka S iota (beal_pp_rig_scale R g) P
                             (\s i. g * w s i) =
            g * beal_pp_rig_cold ka S iota R P w`,
  ASM_SMT_TAC[BEAL_PP_RIG_COLD_EQ; BEAL_PP_RIG_TRIAL_SCALE;
    BEAL_PP_RIG_SCALE_CLAUSES; BEAL_PP_SMUL_EXTEND; BEAL_PP_RIG_CARRIER;
    BEAL_GAUSS_SYSTEM_VALID_HOM; BEAL_PP_VAR_FINITE; BEAL_PP_RIG_TRIAL;
    BEAL_GAUSS_SYSTEM_BASE]);;

let beal_pp_rig_drop = new_definition
 `beal_pp_rig_drop (ka:A ring) (S:idx->bool) (iota:idx->idx->bool)
                   (R:beal_prig) (P:beal_gsys) (w:idx->idx->real)
                   (f:idx->num->real) =
    beal_pp_rig_cold ka S iota R P w -
    beal_gauss_system_cold_price ka
      (beal_pp_var (beal_pp_rig_carrier R) S iota) P
      (beal_pp_rig_trial ka S iota R) (beal_pp_extend w f)`;;

(* The debit: the left side, with possible penalties *)
let beal_pp_rig_debit = new_definition
 `beal_pp_rig_debit (k:K ring) (ka:A ring) (S:idx->bool)
                    (iota:idx->idx->bool) (R:beal_prig) (P:beal_gsys)
                    (V:(K->bool)->bool) (t:real) (w:idx->idx->real)
                    (f:idx->num->real) =
    sum V (\v. tr_arith_place_weight k (INR v) *
               beal_gauss_system_mean P v t
                 (beal_gauss_system_loss ka
                    (beal_pp_var (beal_pp_rig_carrier R) S iota) P
                    (beal_pp_rig_trial ka S iota R) (beal_pp_extend w f)
                    v t))`;;

(* Uses the cost laws *)
let BEAL_PP_RIG_DEBIT_TRANSFER = prove
 (`!(k:K ring) (ka:A ring) e (P:beal_gsys) X S iota (R:beal_prig) V t w f.
        beal_gauss_system k ka e P /\ beal_gauss_system_valid k ka e P /\
        beal_pp_rig ka X S iota R /\
        FINITE X /\ ~(X = {}) /\ FINITE S /\ (!s. s IN S ==> FINITE (iota s)) /\
        FINITE V /\ V SUBSET tr_arith_fin_place k /\ &0 < t /\
        (!s. s IN S ==> f s 0 = &0) /\
        (!s. s IN S ==> !(m:num) (n:num). m <= n ==> f s m <= f s n)
        ==> beal_pp_rig_debit k ka S iota R P V t w (\s (n:num). &0) <=
            beal_pp_rig_debit k ka S iota R P V t w f +
            sum V (\v. tr_arith_place_weight k (INR v)) *
            beal_pp_rig_drop ka S iota R P w f`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_pp_rig_debit; beal_pp_rig_drop; BEAL_PP_RIG_COLD_EQ] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP BEAL_PP_RIG_CARRIER) THEN
  ABBREV_TAC `nu = beal_pp_var X S iota` THEN
  ABBREV_TAC `tt = beal_pp_rig_trial (ka:A ring) S iota (R:beal_prig)` THEN
  ASM_SIMP_TAC[GSYM SUM_RMUL; GSYM SUM_ADD] THEN
  MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `v:K->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM REAL_ADD_LDISTRIB] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[tr_arith_place_weight; REAL_LE_DIV; REAL_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v:K->bool) IN tr_arith_fin_place k` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `beal_gauss_trial (ka:A ring) nu X (tt:beal_gtrial)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PP_RIG_TRIAL; BEAL_GAUSS_SYSTEM_BASE];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (nu:idx->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PP_VAR_FINITE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. beal_mean_bdd (beal_gauss_system_omega (P:beal_gsys) v t)
          (beal_gauss_system_loss (ka:A ring) nu P tt u v t)`
  ASSUME_TAC THENL
   [GEN_TAC THEN ASM_SIMP_TAC[BEAL_GAUSS_SYSTEM_VALID_BDD];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`beal_gauss_system_omega (P:beal_gsys) v t`;
    `beal_gauss_system_mean (P:beal_gsys) v t`;
    `beal_gauss_system_loss (ka:A ring) nu (P:beal_gsys) tt
       (beal_pp_extend w (\s (n:num). &0)) v t`;
    `beal_gauss_system_loss (ka:A ring) nu (P:beal_gsys) tt
       (beal_pp_extend w f) v t`] BEAL_MEAN_SUB) THEN
  ASM_SIMP_TAC[BEAL_GAUSS_SYSTEM_MEAN] THEN
  MATCH_MP_TAC(REAL_ARITH
   `x <= c ==> x = a - b ==> a <= b + c`) THEN
  MATCH_MP_TAC BEAL_MEAN_LE_CONST THEN
  EXISTS_TAC `beal_gauss_system_omega (P:beal_gsys) v t` THEN
  ASM_SIMP_TAC[BEAL_GAUSS_SYSTEM_MEAN] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_MEAN_BDD_SUB];
    ALL_TAC] THEN
  ASM_SMT_TAC[beal_gauss_system_loss; BEAL_GAUSS_SYSTEM_LAB;
    BEAL_GAUSS_SYSTEM_GENERIC_LAB; BEAL_GAUSS_SYSTEM_ARENA; BEAL_PP_RIG_PRICE_LE;
    beal_pp_rig_bid; BEAL_PP_RIG_CARRIER]);;

(* The arithmetic of BEAL_PP_RIG_EMPIRICAL *)
let BEAL_PP_RIG_ESTIMATE = prove
 (`!(J:I->bool) b kappa q d c p a z z' W M c'.
        FINITE J /\ ~(J = {}) /\ &0 < b /\ &0 < kappa /\
        sum J (\i. M i) / &(CARD J) <= b * a /\
        z <= z' + W * (c - p) /\
        z' <= sum J (\i. kappa / b * (M i + d) + (c' i - p) + q * (c - p)) /
              &(CARD J)
        ==> z <= sum J (\i. c' i - c) / &(CARD J) + kappa / b * d +
                 kappa * a + (&1 + q + W) * (c - p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ETA_AX] THEN
  ASM_CASES_TAC `FINITE (J:I->bool)` THEN ASM_SIMP_TAC[SUM_ADD; SUM_SUB;
    SUM_LMUL; SUM_CONST] THEN
  ABBREV_TAC `n = &(CARD (J:I->bool))` THEN
  ABBREV_TAC `sm = sum (J:I->bool) M` THEN
  ABBREV_TAC `sc = sum (J:I->bool) c'` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&0 < n` ASSUME_TAC THENL
   [ASM_SMT_TAC[CARD_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `kappa / b * (sm / n) <= kappa * a` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `kappa / b * (b * a)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE];
      MATCH_MP_TAC REAL_EQ_IMP_LE THEN UNDISCH_TAC `&0 < b` THEN
      CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(kappa / b * (sm + n * d) + sc - n * p + q * (n * c - n * p)) / n =
    kappa / b * (sm / n) + kappa / b * d + sc / n - p + q * (c - p) /\
    (sc - n * c) / n = sc / n - c`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `&0 < n` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

(* The empirical inequality (uses the cost laws) *)
let BEAL_PP_RIG_EMPIRICAL = prove
 (`!(k:K ring) (ka:A ring) e (P:beal_gsys) X S iota (R:beal_prig) V Q alpha
    rho m kappa b q.
        beal_gauss_system k ka e P /\ beal_gauss_system_valid k ka e P /\
        beal_pp_rig ka X S iota R /\
        FINITE X /\ ~(X = {}) /\ FINITE S /\ (!s. s IN S ==> FINITE (iota s)) /\
        FINITE V /\ V SUBSET tr_arith_fin_place k /\
        beal_pp_rig_rms k ka S iota R e rho /\
        (!s. s IN S ==> &0 < m s) /\ &0 < kappa /\ &0 < b /\ &0 <= q
        ==> beal_pp_rig_debit k ka S iota R P V (kappa / b) (beal_pp_wt Q b)
                              (\s (n:num). &0) <=
            sum (complex_embeddings k)
                (\sg. beal_pp_rig_cold ka S iota R P
                        (beal_pp_wt (beal_pp_shift Q kappa alpha (rho sg)) b) -
                      beal_pp_rig_cold ka S iota R P (beal_pp_wt Q b)) /
            &(CARD (complex_embeddings k)) +
            kappa / b * beal_gauss_trial_dim (beal_pp_rig_trial ka S iota R) +
            kappa * sum S (\s. m s / &2) +
            (&1 + q + sum V (\v. tr_arith_place_weight k (INR v))) *
            beal_pp_rig_drop ka S iota R P (beal_pp_wt Q b)
              (beal_pp_charges m alpha b (kappa / (&1 + q)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_GAUSS_SYSTEM_NUMBER_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_GAUSS_SYSTEM_BASE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_COMPLEX_EMBEDDINGS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP COMPLEX_EMBEDDINGS_NONEMPTY) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PP_RIG_CARRIER) THEN
  SUBGOAL_THEN `&0 < kappa / b /\ &0 <= kappa / (&1 + q)` STRIP_ASSUME_TAC
  THENL
   [ASM_SMT_TAC[REAL_LT_DIV];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_PP_ARCH_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `M:(K->complex)->real` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[beal_pp_rig_drop] THEN
  ABBREV_TAC `nu = beal_pp_var X S iota` THEN
  ABBREV_TAC `tt = beal_pp_rig_trial (ka:A ring) S iota (R:beal_prig)` THEN
  SUBGOAL_THEN `beal_gauss_trial (ka:A ring) nu X (tt:beal_gtrial)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PP_RIG_TRIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (nu:idx->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PP_VAR_FINITE];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PP_RIG_ESTIMATE THEN
  MAP_EVERY EXISTS_TAC [`beal_pp_rig_debit (k:K ring) (ka:A ring) S iota
    (R:beal_prig) (P:beal_gsys) V (kappa / b) (beal_pp_wt Q b) (beal_pp_charges m
    alpha b (kappa / (&1 + q)))`; `M:(K->complex)->real`] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
   [`k:K ring`; `ka:A ring`; `e:K->A`; `P:beal_gsys`; `X:idx->bool`;
    `S:idx->bool`; `iota:idx->idx->bool`; `R:beal_prig`;
    `V:(K->bool)->bool`; `kappa / b`; `beal_pp_wt Q b`;
    `beal_pp_charges m alpha b (kappa / (&1 + q))`]
   BEAL_PP_RIG_DEBIT_TRANSFER) THEN
  ASM_REWRITE_TAC[BEAL_PP_CHARGES_ZERO; beal_pp_rig_drop] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[BEAL_PP_CHARGES_MONO];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[beal_pp_rig_debit; BEAL_PP_RIG_COLD_EQ] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `ka:A ring`; `e:K->A`; `P:beal_gsys`; `nu:idx->bool`;
    `X:idx->bool`; `tt:beal_gtrial`;
    `beal_pp_extend (beal_pp_wt Q b)
       (beal_pp_charges m alpha b (kappa / (&1 + q)))`;
    `V:(K->bool)->bool`; `kappa / b`; `M:(K->complex)->real`;
    `\sg:K->complex. beal_pp_extend
        (beal_pp_wt (beal_pp_shift Q kappa alpha (rho sg)) b)
        (\s (n:num). &0)`;
    `\sg:K->complex. beal_pp_extend (beal_pp_wt Q b) (\s (n:num). &0)`;
    `q:real`; `{d:idx->bool | d SUBSET nu}`; `\d:idx->bool. d`]
   BEAL_GAUSS_SYSTEM_VALID_PF_ANY) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[FINITE_POWERSET] THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
  EXISTS_TAC `{}:idx->bool` THEN REWRITE_TAC[EMPTY_SUBSET]);;

type_invention_error := false;;
