(* ========================================================================= *)
(* A sequence of rigs along a zoom of a Gauss system: the frozen (cold) and  *)
(* the warm (thermal) bids as asymptotic quantities, the fee rate, the       *)
(* payability of the penalties, and the product formula inequality for the   *)
(* zoom (BEAL_PP_PF): the weighted means of any bounded lower bounds of      *)
(* frozen minus warm are at most the mean over the embeddings of the growth  *)
(* of the frozen bid under the torus shift, plus the fee.                    *)
(*                                                                           *)
(*   beal_pp_frozen ka S iota P Z R Q          the frozen bid                *)
(*   beal_pp_warm ka S iota P Z R Q v kappa z  the warm bid at the sample z  *)
(*   beal_pp_rate alpha                        the fee per unit              *)
(*   beal_pp_loss_rate alpha                   the penalty loss per unit     *)
(*   beal_pp_payable ka S iota P Z R Q m       the penalties are payable     *)
(*   BEAL_PP_FROZEN_EQ      the frozen bid is the bid over the cold          *)
(*                          laboratory, at every finite place                *)
(*   BEAL_PP_FROZEN_SCALE   the frozen bid of the dilated rigs               *)
(*   BEAL_PP_WARM_LE        the warm bid is at most the frozen bid           *)
(*   BEAL_PP_PF             the product formula inequality                   *)
(* Lemmas: BEAL_PP_COLD_PRICE_LAB (BEAL_GAUSS_ZOOM_LOSS_COLD for the trials  *)
(* of a sequence of rigs at any weights, as an equality of asymptotic        *)
(* quantities; used by BEAL_PP_FROZEN_EQ and by BEAL_PP_PRICE_CHARGE of      *)
(* Beal/beal_power_price_loss.ml), BEAL_PP_DEBIT_LOWER, BEAL_PP_ARCH_EXPECT, *)
(* BEAL_PP_CLOSE, BEAL_PP_DIM_VANISH, and the tactic BEAL_PP_ASYM_ADD2_TAC.  *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The system is P:beal_gsys over e:K->A and the zoom is Z:beal_gzoom,     *)
(*   with beal_gauss_system k ka e P, beal_gauss_zoom k P Z                  *)
(*   (Beal/beal_gauss_system.ml) and beal_gauss_system_valid k ka e P (the   *)
(*   system is valid). The index type of the zoom is the type variable J of  *)
(*   beal_gzoom, its ultrafilter is beal_gauss_zoom_u Z, and its numbers     *)
(*   b j are beal_gauss_zoom_b Z j:num, cast to the reals by &.              *)
(* - The sequence of rigs is X:num->idx->bool and R:num->beal_prig with      *)
(*   !n. beal_pp_rig ka (X n) S iota (R n) /\ FINITE (X n) /\ ~(X n = {});   *)
(*   S and the iota s are finite. All of this typing is explicit in the      *)
(*   hypotheses.                                                             *)
(* - Asymptotic quantities for the ultrafilter of the zoom: beal_pp_frozen   *)
(*   and beal_pp_warm are REPRESENTATIVES J->real (the index j is the last   *)
(*   argument of the constants), a constant a is \j. a, the operations are   *)
(*   at the indices, equality is beal_asym_eq and the order is beal_asym_le  *)
(*   (Beal/beal_asymptotic.ml).                                              *)
(* - beal_pp_warm: the place v and kappa of the sample                       *)
(*   z IN beal_gauss_zoom_z Z v kappa are arguments, before z; the           *)
(*   laboratory of z at j is beal_gauss_system_lab P v (kappa / &(b j))      *)
(*   (beal_gauss_zoom_pr Z v kappa z j), and the cold laboratory at j is     *)
(*   beal_gauss_system_lab P v (beal_gauss_zoom_t Z j)                       *)
(*   (beal_gauss_zoom_cold Z v j).                                           *)
(* - The system P is an argument of beal_pp_frozen, beal_pp_warm and         *)
(*   beal_pp_payable.                                                        *)
(* - The lower bounds are g:(K->bool)->ZT->real, used at the finite places   *)
(*   v IN V and the samples z IN beal_gauss_zoom_z Z v kappa; bounded is     *)
(*   beal_mean_bdd on that set; the mean is beal_gauss_zoom_mean Z v kappa.  *)
(* - The condition on the sizes of the rigs is                               *)
(*   ((\n. lib_rlog (&(CARD (X n))) / &n) ---> &0) sequentially.             *)
(* - The bounds of the growth are H:(K->complex)->real, with their           *)
(*   hypothesis for sg IN complex_embeddings k; the mean over the embeddings *)
(*   is the sum divided by the cardinal.                                     *)
(* - The cost laws: the file needs Beal/beal_cone.ml; BEAL_PP_PF applies     *)
(*   BEAL_PP_RIG_EMPIRICAL of Beal/beal_power_price_empirical.ml, which      *)
(*   uses them.                                                              *)
(* - BEAL_PP_ARCH_EXPECT: the index set is a finite set s:I->bool; the       *)
(*   ultrafilter is u:(J)net with lib_ultrafilter u.                         *)
(* Inputs: Beal/beal_power_price_empirical.ml, Beal/beal_asymptotic.ml,      *)
(* Beal/beal_gauss_calm.ml (BEAL_GAUSS_SYSTEM_VALID_DOMINATED,               *)
(* BEAL_GAUSS_ZOOM_LOSS_COLD; through it Beal/beal_gauss_zoom.ml),           *)
(* Beal/beal_cone.ml.                                                        *)
(* Arithmetic priority: real; natural number variables are annotated.        *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_power_price_empirical.ml";;
needs "Beal/beal_asymptotic.ml";;
needs "Beal/beal_gauss_calm.ml";;
needs "Beal/beal_cone.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The frozen and the warm bids.                                             *)
(* ------------------------------------------------------------------------- *)

(* The frozen bid (a representative: the index j is the last argument) *)
let beal_pp_frozen = new_definition
 `beal_pp_frozen (ka:A ring) (S:idx->bool) (iota:idx->idx->bool)
                 (P:beal_gsys) (Z:beal_gzoom) (R:num->beal_prig)
                 (Q:idx->idx->real) (j:J) =
    beal_pp_rig_cold ka S iota (R (beal_gauss_zoom_b Z j)) P
      (beal_pp_wt Q (&(beal_gauss_zoom_b Z j)))`;;

(* BEAL_GAUSS_ZOOM_LOSS_COLD for the trials of a sequence of rigs: along a   *)
(* zoom the cold price of the trial of the rig at the weights w is the       *)
(* price over the cold laboratory; used by BEAL_PP_FROZEN_EQ and by          *)
(* BEAL_PP_PRICE_CHARGE of Beal/beal_power_price_loss.ml                     *)
let BEAL_PP_COLD_PRICE_LAB = prove
 (`!(k:K ring) (ka:A ring) e (P:beal_gsys) (Z:beal_gzoom) X S iota
    (R:num->beal_prig) v (w:num->idx->real).
        beal_gauss_system k ka e P /\ beal_gauss_zoom k P Z /\
        beal_gauss_system_valid k ka e P /\
        FINITE S /\ (!s. s IN S ==> FINITE (iota s)) /\
        (!n:num. beal_pp_rig ka (X n) S iota (R n) /\
                 FINITE (X n) /\ ~(X n = {})) /\
        v IN tr_arith_fin_place k
        ==> beal_asym_eq (beal_gauss_zoom_u Z)
              (\j. beal_gauss_system_cold_price ka
                     (beal_pp_var (X (beal_gauss_zoom_b Z j)) S iota) P
                     (beal_pp_rig_trial ka S iota (R (beal_gauss_zoom_b Z j)))
                     (w (beal_gauss_zoom_b Z j)))
              (\j. beal_gauss_trial_price ka
                     (beal_pp_var (X (beal_gauss_zoom_b Z j)) S iota)
                     (beal_pp_rig_trial ka S iota (R (beal_gauss_zoom_b Z j)))
                     (beal_gauss_system_arena P)
                     (beal_gauss_system_lab P v (beal_gauss_zoom_t Z j)
                        (beal_gauss_zoom_cold Z v j))
                     (w (beal_gauss_zoom_b Z j)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[BEAL_ASYM_MK_EQ] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `ka:A ring`; `e:K->A`; `P:beal_gsys`; `Z:beal_gzoom`;
    `v:K->bool`; `\n:num. beal_pp_var ((X:num->idx->bool) n) S iota`;
    `X:num->idx->bool`;
    `\n:num. beal_pp_rig_trial (ka:A ring) S iota ((R:num->beal_prig) n)`;
    `w:num->idx->real`] BEAL_GAUSS_ZOOM_LOSS_COLD) THEN
  ASM_REWRITE_TAC[beal_gauss_system_loss] THEN
  ASM_SMT_TAC[BEAL_PP_VAR_FINITE; BEAL_PP_RIG_TRIAL; BEAL_GAUSS_SYSTEM_BASE]);;

let BEAL_PP_FROZEN_EQ = prove
 (`!(k:K ring) (ka:A ring) e (P:beal_gsys) (Z:beal_gzoom) X S iota
    (R:num->beal_prig) Q v.
        beal_gauss_system k ka e P /\ beal_gauss_zoom k P Z /\
        beal_gauss_system_valid k ka e P /\
        FINITE S /\ (!s. s IN S ==> FINITE (iota s)) /\
        (!n:num. beal_pp_rig ka (X n) S iota (R n) /\
                 FINITE (X n) /\ ~(X n = {})) /\
        v IN tr_arith_fin_place k
        ==> beal_asym_eq (beal_gauss_zoom_u Z)
              (beal_pp_frozen ka S iota P Z R Q)
              (\j. beal_pp_rig_bid ka S iota (R (beal_gauss_zoom_b Z j))
                     (beal_gauss_system_arena P)
                     (beal_gauss_system_lab P v (beal_gauss_zoom_t Z j)
                        (beal_gauss_zoom_cold Z v j))
                     (beal_pp_wt Q (&(beal_gauss_zoom_b Z j))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!n:num. beal_pp_rig_carrier ((R:num->beal_prig) n) = X n`
  ASSUME_TAC THENL [ASM_SMT_TAC[BEAL_PP_RIG_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `ka:A ring`; `e:K->A`; `P:beal_gsys`; `Z:beal_gzoom`;
    `X:num->idx->bool`; `S:idx->bool`; `iota:idx->idx->bool`;
    `R:num->beal_prig`; `v:K->bool`;
    `\n:num. beal_pp_extend (beal_pp_wt Q (&n)) (\s (n:num). &0)`]
   BEAL_PP_COLD_PRICE_LAB) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN
  BINOP_TAC THEN
  ASM_REWRITE_TAC[FUN_EQ_THM; beal_pp_frozen; BEAL_PP_RIG_COLD_EQ;
                  beal_pp_rig_bid]);;

(* The frozen bid of the dilated rigs (the two sequences are equal) *)
let BEAL_PP_FROZEN_SCALE = prove
 (`!(k:K ring) (ka:A ring) e (P:beal_gsys) (Z:beal_gzoom) X S iota
    (R:num->beal_prig) Q g.
        beal_gauss_system k ka e P /\ beal_gauss_zoom k P Z /\
        beal_gauss_system_valid k ka e P /\
        FINITE S /\ (!s. s IN S ==> FINITE (iota s)) /\
        (!n:num. beal_pp_rig ka (X n) S iota (R n) /\
                 FINITE (X n) /\ ~(X n = {})) /\
        &0 < g
        ==> beal_asym_eq (beal_gauss_zoom_u Z)
              (beal_pp_frozen ka S iota P Z (\n. beal_pp_rig_scale (R n) g)
                              (\s i. g * Q s i))
              (\j. g * beal_pp_frozen ka S iota P Z R Q j)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_pp_frozen ka S iota (P:beal_gsys) (Z:beal_gzoom)
                   (\n. beal_pp_rig_scale ((R:num->beal_prig) n) g)
                   (\s i. g * Q s i) =
    (\j. g * beal_pp_frozen ka S iota P Z R Q j)`
   (fun th -> REWRITE_TAC[th; BEAL_ASYM_EQ_REFL]) THEN
  REWRITE_TAC[FUN_EQ_THM; beal_pp_frozen] THEN X_GEN_TAC `j:J` THEN
  SUBGOAL_THEN
   `beal_pp_wt (\s i. g * Q s i) (&(beal_gauss_zoom_b (Z:beal_gzoom) j)) =
    (\s i. g * beal_pp_wt Q (&(beal_gauss_zoom_b Z j)) s i)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; beal_pp_wt; real_div; REAL_MUL_ASSOC];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_PP_RIG_COLD_SCALE]);;

(* The warm bid at a sample z of beal_gauss_zoom_z Z v kappa *)
let beal_pp_warm = new_definition
 `beal_pp_warm (ka:A ring) (S:idx->bool) (iota:idx->idx->bool)
               (P:beal_gsys) (Z:beal_gzoom) (R:num->beal_prig)
               (Q:idx->idx->real) (v:K->bool) (kappa:real) (z:ZT) (j:J) =
    beal_pp_rig_bid ka S iota (R (beal_gauss_zoom_b Z j))
      (beal_gauss_system_arena P)
      (beal_gauss_system_lab P v (kappa / &(beal_gauss_zoom_b Z j))
         (beal_gauss_zoom_pr Z v kappa z j))
      (beal_pp_wt Q (&(beal_gauss_zoom_b Z j)))`;;

(* Proved from BEAL_GAUSS_SYSTEM_VALID_DOMINATED *)
let BEAL_PP_WARM_LE = prove
 (`!(k:K ring) (ka:A ring) e (P:beal_gsys) (Z:beal_gzoom) X S iota
    (R:num->beal_prig) Q v kappa z.
        beal_gauss_system k ka e P /\ beal_gauss_zoom k P Z /\
        beal_gauss_system_valid k ka e P /\
        FINITE S /\ (!s. s IN S ==> FINITE (iota s)) /\
        (!n:num. beal_pp_rig ka (X n) S iota (R n) /\
                 FINITE (X n) /\ ~(X n = {})) /\
        v IN tr_arith_fin_place k /\ &0 < kappa /\
        z IN beal_gauss_zoom_z Z v kappa
        ==> beal_asym_le (beal_gauss_zoom_u Z)
              (beal_pp_warm ka S iota P Z R Q v kappa z)
              (beal_pp_frozen ka S iota P Z R Q)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_ASYM_MONOTONE_MK THEN
  ASM_SMT_TAC[beal_pp_warm; beal_pp_frozen; BEAL_PP_RIG_COLD_EQ; beal_pp_rig_bid;
    BEAL_PP_RIG_CARRIER; BEAL_GAUSS_SYSTEM_VALID_DOMINATED; BEAL_PP_VAR_FINITE;
    BEAL_PP_RIG_TRIAL; BEAL_GAUSS_SYSTEM_BASE; REAL_LT_DIV; BEAL_GAUSS_ZOOM_B_POS;
    BEAL_GAUSS_ZOOM_PR]);;

let BEAL_PP_DEBIT_LOWER = prove
 (`!(k:K ring) (ka:A ring) e (P:beal_gsys) (Z:beal_gzoom) X S iota
    (R:num->beal_prig) Q V kappa g.
        beal_gauss_system k ka e P /\ beal_gauss_zoom k P Z /\
        beal_gauss_system_valid k ka e P /\
        FINITE S /\ (!s. s IN S ==> FINITE (iota s)) /\
        (!n:num. beal_pp_rig ka (X n) S iota (R n) /\
                 FINITE (X n) /\ ~(X n = {})) /\
        FINITE V /\ V SUBSET tr_arith_fin_place k /\ &0 < kappa /\
        (!v. v IN V ==> beal_mean_bdd (beal_gauss_zoom_z Z v kappa) (g v)) /\
        (!v z. v IN V /\ z IN beal_gauss_zoom_z Z v kappa
               ==> beal_asym_le (beal_gauss_zoom_u Z)
                     (\j. g v z)
                     (\j. beal_pp_frozen ka S iota P Z R Q j -
                          beal_pp_warm ka S iota P Z R Q v kappa z j))
        ==> beal_asym_le (beal_gauss_zoom_u Z)
              (\j. sum V (\v. tr_arith_place_weight k (INR v) *
                              beal_gauss_zoom_mean Z v kappa (g v)))
              (\j. beal_pp_rig_debit k ka S iota (R (beal_gauss_zoom_b Z j)) P
                     V (kappa / &(beal_gauss_zoom_b Z j))
                     (beal_pp_wt Q (&(beal_gauss_zoom_b Z j)))
                     (\s (n:num). &0))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[beal_pp_rig_debit] THEN
  MATCH_MP_TAC BEAL_ASYM_LE_SUM THEN ASM_SIMP_TAC[] THEN
  X_GEN_TAC `v:K->bool` THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_ASYM_LE_LMUL THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[tr_arith_place_weight; REAL_LE_DIV; REAL_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v:K->bool) IN tr_arith_fin_place k` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `field (ka:A ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_GAUSS_SYSTEM_BASE]; ALL_TAC] THEN
  REWRITE_TAC[beal_asym_le] THEN
  MATCH_MP_TAC BEAL_GAUSS_ZOOM_FATOU THEN EXISTS_TAC `k:K ring` THEN
  ASM_SIMP_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_GAUSS_SYSTEM_VALID_BDD; BEAL_PP_VAR_FINITE;
      BEAL_PP_RIG_TRIAL; REAL_LT_DIV; BEAL_GAUSS_ZOOM_B_POS; BEAL_PP_RIG_CARRIER];
    ASM_SMT_TAC[BEAL_GAUSS_SYSTEM_VALID_NONNEG; BEAL_PP_VAR_FINITE;
      BEAL_PP_RIG_TRIAL; REAL_LT_DIV; BEAL_GAUSS_ZOOM_B_POS; BEAL_PP_RIG_CARRIER];
    X_GEN_TAC `z:ZT` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`v:K->bool`; `z:ZT`]) THEN
  ASM_SIMP_TAC[beal_asym_le; beal_pp_frozen; beal_pp_warm;
                  BEAL_PP_RIG_COLD_EQ; beal_pp_rig_bid;
                  beal_gauss_system_loss]]);;

(* ------------------------------------------------------------------------- *)
(* The fee, payability.                                                      *)
(* ------------------------------------------------------------------------- *)

(* The fee per unit *)
let beal_pp_rate = new_definition
 `beal_pp_rate (alpha:real) =
    alpha + (&1 - euler_mascheroni) / &2 + exp(-- &2 * alpha) / &2`;;

(* Penalty loss per unit *)
let beal_pp_loss_rate = new_definition
 `beal_pp_loss_rate (alpha:real) =
    alpha - euler_mascheroni / &2 + exp(-- &2 * alpha) / &2`;;

let beal_pp_payable = new_definition
 `beal_pp_payable (ka:A ring) (S:idx->bool) (iota:idx->idx->bool)
                  (P:beal_gsys) (Z:beal_gzoom) (R:num->beal_prig)
                  (Q:idx->idx->real) (m:idx->real) <=>
    !alpha eps.
        &0 < eps
        ==> beal_asym_le (beal_gauss_zoom_u Z)
              (\j. beal_pp_rig_drop ka S iota (R (beal_gauss_zoom_b Z j)) P
                     (beal_pp_wt Q (&(beal_gauss_zoom_b Z j)))
                     (beal_pp_charges m alpha (&(beal_gauss_zoom_b Z j)) eps))
              (\j. eps * sum S (\s. m s * beal_pp_loss_rate alpha))`;;

(* ------------------------------------------------------------------------- *)
(* The product formula inequality.                                           *)
(* ------------------------------------------------------------------------- *)

(* Asymptotic inequalities pass to the mean over a finite set *)
let BEAL_PP_ARCH_EXPECT = prove
 (`!(u:(J)net) (s:I->bool) f ff.
        lib_ultrafilter u /\ FINITE s /\
        (!i. i IN s ==> beal_asym_le u (\j. f j i) (\j. ff i))
        ==> beal_asym_le u (\j. sum s (\i. f j i) / &(CARD s))
                           (\j. sum s (\i. ff i) / &(CARD s))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[real_div] THEN
  ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN
  ASM_SIMP_TAC[BEAL_ASYM_LE_LMUL; REAL_LE_INV_EQ; REAL_POS; BEAL_ASYM_LE_SUM]);;

let BEAL_PP_CLOSE = prove
 (`!a c kappa W x y.
        (!q. &0 <= q
             ==> a <= c + kappa * x +
                      (&1 + q + W) * (kappa / (&1 + q) * y))
        ==> a <= c + kappa * (x + y)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
  ABBREV_TAC `d = a - (c + kappa * (x + y))` THEN
  ABBREV_TAC `q = abs(W * kappa * y) / d` THEN
  SUBGOAL_THEN `&0 <= q` ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `q:real`) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(&1 + q + W) * (kappa / (&1 + q) * y) =
    kappa * y + (W * kappa * y) / (&1 + q)`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&0 <= q` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  SUBGOAL_THEN `(W * kappa * y) / (&1 + q) < d` MP_TAC THENL
   [ALL_TAC; EXPAND_TAC "d" THEN REAL_ARITH_TAC] THEN
  ASM_SMT_TAC[REAL_LT_LDIV_EQ; REAL_DIV_LMUL]);;

let BEAL_PP_DIM_VANISH = prove
 (`!(k:K ring) (ka:A ring) (P:beal_gsys) (Z:beal_gzoom) X S iota
    (R:num->beal_prig) kappa.
        beal_gauss_zoom k P Z /\
        FINITE S /\ (!s. s IN S ==> FINITE (iota s)) /\
        (!n:num. beal_pp_rig ka (X n) S iota (R n) /\
                 FINITE (X n) /\ ~(X n = {})) /\
        ((\n. lib_rlog (&(CARD (X n))) / &n) ---> &0) sequentially
        ==> beal_asym_eq (beal_gauss_zoom_u Z)
              (\j. kappa / &(beal_gauss_zoom_b Z j) *
                   beal_gauss_trial_dim
                     (beal_pp_rig_trial ka S iota (R (beal_gauss_zoom_b Z j))))
              (\j. &0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[BEAL_ASYM_MK_EQ_ZERO] THEN
  SUBGOAL_THEN
   `(\j:J. kappa / &(beal_gauss_zoom_b (Z:beal_gzoom) j) *
           beal_gauss_trial_dim
             (beal_pp_rig_trial (ka:A ring) S iota
                ((R:num->beal_prig) (beal_gauss_zoom_b Z j)))) =
    (\j. (kappa * (&1 + &(CARD (S:idx->bool)))) *
         (\n:num. lib_rlog (&(CARD ((X:num->idx->bool) n))) / &n)
         (beal_gauss_zoom_b Z j))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[BEAL_PP_RIG_TRIAL_DIM];
    ALL_TAC] THEN
  ASM_SMT_TAC[REALLIM_NULL_LMUL; BEAL_GAUSS_ZOOM_TENDSTO_B; tendsto_real;
    lib_tendsto]);;

(* A tactic: split a goal                                                    *)
(* beal_asym_le u (\j. a + b) (\j. c + d) into the two goals for a, c and    *)
(* for b, d (BEAL_ASYM_LE_ADD2 with the instances read off the goal)         *)
let BEAL_PP_ASYM_ADD2_TAC : tactic =
  fun (asl,w) ->
    let l = rand(rator w) and r = rand w in
    let u = rand(rator(rator w)) in
    let j,lb = dest_abs l and j',rb = dest_abs r in
    let a,b = dest_binary "real_add" lb
    and c,d = dest_binary "real_add" rb in
    (MP_TAC(ISPECL [u; mk_abs(j,a); mk_abs(j',c); mk_abs(j,b); mk_abs(j',d)]
       BEAL_ASYM_LE_ADD2) THEN
     REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC) (asl,w);;

(* The product formula inequality (uses the cost laws) *)
let BEAL_PP_PF = prove
 (`!(k:K ring) (ka:A ring) e (P:beal_gsys) (Z:beal_gzoom) X S iota
    (R:num->beal_prig) Q m rho V kappa alpha g H.
        beal_gauss_system k ka e P /\ beal_gauss_zoom k P Z /\
        beal_gauss_system_valid k ka e P /\
        FINITE S /\ (!s. s IN S ==> FINITE (iota s)) /\
        (!n:num. beal_pp_rig ka (X n) S iota (R n) /\
                 FINITE (X n) /\ ~(X n = {})) /\
        (!s. s IN S ==> &0 < m s) /\
        beal_pp_payable ka S iota P Z R Q m /\
        ((\n. lib_rlog (&(CARD (X n))) / &n) ---> &0) sequentially /\
        (!n:num. beal_pp_rig_rms k ka S iota (R n) e rho) /\
        FINITE V /\ V SUBSET tr_arith_fin_place k /\ &0 < kappa /\
        (!v. v IN V ==> beal_mean_bdd (beal_gauss_zoom_z Z v kappa) (g v)) /\
        (!v z. v IN V /\ z IN beal_gauss_zoom_z Z v kappa
               ==> beal_asym_le (beal_gauss_zoom_u Z)
                     (\j. g v z)
                     (\j. beal_pp_frozen ka S iota P Z R Q j -
                          beal_pp_warm ka S iota P Z R Q v kappa z j)) /\
        (!sg. sg IN complex_embeddings k
              ==> beal_asym_le (beal_gauss_zoom_u Z)
                    (\j. beal_pp_frozen ka S iota P Z R
                           (beal_pp_shift Q kappa alpha (rho sg)) j -
                         beal_pp_frozen ka S iota P Z R Q j)
                    (\j. H sg))
        ==> sum V (\v. tr_arith_place_weight k (INR v) *
                       beal_gauss_zoom_mean Z v kappa (g v)) <=
            sum (complex_embeddings k) (\sg. H sg) /
            &(CARD (complex_embeddings k)) +
            kappa * sum S (\s. m s * beal_pp_rate alpha)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `sum (S:idx->bool) (\s. m s * beal_pp_rate alpha) =
    sum S (\s. m s / &2) + sum S (\s. m s * beal_pp_loss_rate alpha)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[SUM_ADD; SUM_EQ; beal_pp_rate; beal_pp_loss_rate];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PP_CLOSE THEN
  EXISTS_TAC `sum (V:(K->bool)->bool)
                  (\v. tr_arith_place_weight (k:K ring) (INR v))` THEN
  X_GEN_TAC `q:real` THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_GAUSS_ZOOM_U) THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC I
   [GSYM(MATCH_MP BEAL_ASYM_CONST_LE th)]) THEN
  TRANS_TAC BEAL_ASYM_LE_TRANS `\j:J. beal_pp_rig_debit (k:K ring) (ka:A ring) S
    iota ((R:num->beal_prig) (beal_gauss_zoom_b (Z:beal_gzoom) j)) (P:beal_gsys) V
    (kappa / &(beal_gauss_zoom_b Z j)) (beal_pp_wt Q (&(beal_gauss_zoom_b Z j)))
    (\s (n:num). &0)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_PP_DEBIT_LOWER THEN
    MAP_EVERY EXISTS_TAC [`e:K->A`; `X:num->idx->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  W(fun (asl,w) ->
    let th = ISPECL
     [`k:K ring`; `ka:A ring`; `e:K->A`; `P:beal_gsys`;
      `(X:num->idx->bool) (beal_gauss_zoom_b (Z:beal_gzoom) (j:J))`;
      `S:idx->bool`; `iota:idx->idx->bool`;
      `(R:num->beal_prig) (beal_gauss_zoom_b (Z:beal_gzoom) (j:J))`;
      `V:(K->bool)->bool`; `Q:idx->idx->real`; `alpha:real`;
      `rho:(K->complex)->idx->idx->real`; `m:idx->real`; `kappa:real`;
      `&(beal_gauss_zoom_b (Z:beal_gzoom) (j:J))`; `q:real`]
     BEAL_PP_RIG_EMPIRICAL in
    let ej = rand(snd(dest_imp(concl th))) in
    MATCH_MP_TAC BEAL_ASYM_LE_TRANS THEN
    EXISTS_TAC (mk_abs(`j:J`,ej)) THEN CONJ_TAC THENL
     [MATCH_MP_TAC BEAL_ASYM_MONOTONE_MK THEN X_GEN_TAC `j:J` THEN
      BETA_TAC THEN MATCH_MP_TAC th THEN
      ASM_SMT_TAC[BEAL_GAUSS_ZOOM_B_POS];
      ALL_TAC]) THEN
  BEAL_PP_ASYM_ADD2_TAC THENL
   [MATCH_MP_TAC BEAL_PP_ARCH_EXPECT THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_GAUSS_SYSTEM_NUMBER_FIELD) THEN
    ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS] THEN
    X_GEN_TAC `sg:K->complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `sg:K->complex`) THEN
    ASM_REWRITE_TAC[beal_pp_frozen];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (RAND_CONV o ABS_CONV) [GSYM REAL_ADD_LID] THEN
  BEAL_PP_ASYM_ADD2_TAC THENL
   [ASM_SMT_TAC[BEAL_ASYM_PRE_EQ; BEAL_PP_DIM_VANISH];
    ALL_TAC] THEN
  BEAL_PP_ASYM_ADD2_TAC THENL
   [REWRITE_TAC[BEAL_ASYM_LE_REFL]; ALL_TAC] THEN
  MATCH_MP_TAC BEAL_ASYM_LE_LMUL THEN ASM_SMT_TAC[SUM_POS_LE;
    tr_arith_place_weight; REAL_LE_DIV; beal_pp_payable; REAL_LT_DIV]);;

type_invention_error := false;;
