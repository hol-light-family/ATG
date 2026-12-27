(* ========================================================================= *)
(* Calm comparison consequences for trials in a valid Gauss system: the      *)
(* laboratory prices of a trial are dominated by its cold price, the mean    *)
(* loss tends to 0 with the temperature, and along a zoom the losses at the  *)
(* cold samples tend to 0.                                                   *)
(*                                                                           *)
(* The theorems (no definition).                                             *)
(*   BEAL_GAUSS_SYSTEM_VALID_DOMINATED     the laboratory prices are         *)
(*                                         dominated by the cold price       *)
(*   BEAL_GAUSS_SYSTEM_VALID_MEAN_TENDSTO  the mean loss tends to 0          *)
(*   BEAL_GAUSS_ZOOM_LOSS_COLD             the losses at the cold samples    *)
(*                                                                           *)
(* Encoding (systems, zooms: Beal/beal_gauss_system.ml; trials, the cold     *)
(* price, the loss, beal_gauss_system_valid: Beal/beal_gauss_trial.ml,       *)
(* Beal/beal_gauss_valid.ml).                                                *)
(* - nu, X are sets nu, X:idx->bool with FINITE nu, FINITE X, ~(X = {}); a   *)
(*   trial is tt:beal_gtrial with beal_gauss_trial ka nu X tt; w is          *)
(*   w:idx->real. The loss at a sample s IN beal_gauss_system_omega S v t    *)
(*   is beal_gauss_system_loss ka nu S tt w v t s (v and t explicit).        *)
(* - BEAL_GAUSS_SYSTEM_VALID_MEAN_TENDSTO: the temperatures t d are taken    *)
(*   along a net l:(D)net; that they tend to 0 from above is written out:    *)
(*   (t ---> &0) l /\ eventually (\d. &0 < t d) l.                           *)
(* - BEAL_GAUSS_ZOOM_LOSS_COLD: the families are nu, X:num->idx->bool,       *)
(*   tt:num->beal_gtrial, w:num->idx->real. The sample                       *)
(*   beal_gauss_zoom_cold Q v j lies in                                      *)
(*   beal_gauss_system_omega S v (beal_gauss_zoom_t Q j): these are the v, t *)
(*   arguments of the loss.                                                  *)
(* - beal_gauss_system k ka i S is a hypothesis of                           *)
(*   BEAL_GAUSS_SYSTEM_VALID_MEAN_TENDSTO and of the zoom statement          *)
(*   (they use that beal_gauss_system_mean S v t is a mean);                 *)
(*   BEAL_GAUSS_SYSTEM_VALID_DOMINATED is proved without it.                 *)
(* - BEAL_GAUSS_ZOOM_LOSS_COLD has the hypotheses on the trials for every n  *)
(*   (the proof uses them for 0 < n only).                                   *)
(* Inputs: Beal/beal_gauss_valid.ml (beal_gauss_system_valid and its         *)
(* conjuncts), Beal/beal_gauss_zoom.ml (through it                           *)
(* Beal/beal_gauss_system.ml: the conjunct BEAL_GAUSS_ZOOM_CALM_COLD of a    *)
(* zoom). The three statements are proved from these conjuncts.              *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 3 of the 4 theorems of this file are kept.    *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_gauss_valid.ml";;
needs "Beal/beal_gauss_zoom.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Valid systems.                                                            *)
(* ------------------------------------------------------------------------- *)

let BEAL_GAUSS_SYSTEM_VALID_DOMINATED = prove
 (`!(k:K ring) (ka:A ring) i (S:beal_gsys) nu X (tt:beal_gtrial) w v t s.
        beal_gauss_system_valid k ka i S /\
        FINITE nu /\ FINITE X /\ ~(X = {}) /\ beal_gauss_trial ka nu X tt /\
        v IN tr_arith_fin_place k /\ &0 < t /\
        s IN beal_gauss_system_omega S v t
        ==> beal_gauss_trial_price ka nu tt (beal_gauss_system_arena S)
                                   (beal_gauss_system_lab S v t s) w <=
            beal_gauss_system_cold_price ka nu S tt w`,
  ASM_SMT_TAC[BEAL_GAUSS_SYSTEM_VALID_NONNEG; beal_gauss_system_loss]);;

let BEAL_GAUSS_SYSTEM_VALID_MEAN_TENDSTO = prove
 (`!(k:K ring) (ka:A ring) i (S:beal_gsys) nu X (tt:beal_gtrial) v
    (l:(D)net) w t.
        beal_gauss_system k ka i S /\ beal_gauss_system_valid k ka i S /\
        FINITE nu /\ FINITE X /\ ~(X = {}) /\ beal_gauss_trial ka nu X tt /\
        v IN tr_arith_fin_place k /\
        (t ---> &0) l /\ eventually (\d. &0 < t d) l
        ==> ((\d. beal_gauss_system_mean S v (t d)
                    (beal_gauss_system_loss ka nu S tt (w d) v (t d))) --->
             &0) l`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_GAUSS_SYSTEM_VALID_BOUND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `C:real`) THEN
  MATCH_MP_TAC REALLIM_NULL_COMPARISON THEN
  EXISTS_TAC `\d:D. (t:D->real) d * C` THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT]
      EVENTUALLY_MONO)) THEN
    ASM_SMT_TAC[BEAL_MEAN_NONNEG; BEAL_GAUSS_SYSTEM_MEAN;
      BEAL_GAUSS_SYSTEM_VALID_BDD; BEAL_GAUSS_SYSTEM_VALID_NONNEG];
    MATCH_MP_TAC REALLIM_NULL_RMUL THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Zooms.                                                                    *)
(* ------------------------------------------------------------------------- *)

let BEAL_GAUSS_ZOOM_LOSS_COLD = prove
 (`!(k:K ring) (ka:A ring) i (S:beal_gsys) (Q:beal_gzoom) v
    (nu:num->idx->bool) X (tt:num->beal_gtrial) (w:num->idx->real).
        beal_gauss_system k ka i S /\ beal_gauss_zoom k S Q /\
        beal_gauss_system_valid k ka i S /\ v IN tr_arith_fin_place k /\
        (!n:num. FINITE (nu n) /\ FINITE (X n) /\ ~(X n = {}) /\
                 beal_gauss_trial ka (nu n) (X n) (tt n))
        ==> ((\j. beal_gauss_system_loss ka (nu (beal_gauss_zoom_b Q j)) S
                    (tt (beal_gauss_zoom_b Q j)) (w (beal_gauss_zoom_b Q j))
                    v (beal_gauss_zoom_t Q j) (beal_gauss_zoom_cold Q v j))
             ---> &0) (beal_gauss_zoom_u Q)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BEAL_GAUSS_ZOOM_CALM_COLD THEN MAP_EVERY EXISTS_TAC [`k:K ring`;
    `S:beal_gsys`] THEN ASM_SIMP_TAC[BEAL_GAUSS_SYSTEM_VALID_BDD;
    BEAL_GAUSS_SYSTEM_VALID_NONNEG; BEAL_GAUSS_SYSTEM_VALID_MEAN_TENDSTO;
    REALLIM_WITHINREAL_ID; EVENTUALLY_WITHINREAL; IN_ELIM_THM; REAL_LT_01]);;

type_invention_error := false;;
