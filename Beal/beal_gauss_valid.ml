(* ========================================================================= *)
(* The body and the cone price of a Gauss trial over an arena and a price,   *)
(* the cold price and the loss of a trial in a Gauss system, and the valid   *)
(* systems: homogeneity of the cold price, losses that are nonnegative,      *)
(* bounded and of mean O(t), and the empirical product formula inequality.   *)
(*                                                                           *)
(*   beal_gauss_trial_body ka nu tt a p w        the body of a trial         *)
(*   beal_gauss_trial_price ka nu tt a p w       its cone price              *)
(*   beal_gauss_system_cold_price ka nu S tt w   the cold price              *)
(*   beal_gauss_system_loss ka nu S tt w v t s   the loss                    *)
(*   beal_gauss_system_valid k ka i S            the valid systems           *)
(*   BEAL_GAUSS_TRIAL_BODY, BEAL_GAUSS_TRIAL_BODY_SEP                        *)
(*                                  the body is a body, and it is separated  *)
(*   BEAL_GAUSS_SYSTEM_VALID_HOM, _NONNEG, _BDD, _BOUND, _PF                 *)
(*                                  the conjuncts of beal_gauss_system_valid *)
(* The existence of Gauss systems is no constant and no statement of this    *)
(* file: it is the theorem BEAL_GAUSS_EXISTENCE of                           *)
(* Beal/beal_gauss_existence.ml.                                             *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Trials, arenas, systems: Beal/beal_gauss_trial.ml and                   *)
(*   Beal/beal_gauss_system.ml. A trial tt:beal_gtrial knows its set X       *)
(*   (beal_gauss_trial_carrier tt), so body, price, cold price and loss      *)
(*   take no carrier argument; they take the field ka and the set nu of the  *)
(*   variables (both needed by the leg of a trial). The price p:beal_pmb is  *)
(*   its own price model; the body is a body over p on the carrier of the    *)
(*   trial.                                                                  *)
(* - beal_gauss_trial_body: the view body of the taps plus the sum over the  *)
(*   sites s of the leg of the trial at s, placed at                         *)
(*   beal_gauss_trial_site tt s; the sum is beal_cone_body_sum over the      *)
(*   finite set beal_gauss_trial_s tt.                                       *)
(* - beal_gauss_trial_price is beal_cone_body_cost, the limit chosen by @    *)
(*   (Beal/beal_cone_price.ml).                                              *)
(* - beal_gauss_system_loss has the arguments v, t of the sample set before  *)
(*   the sample s, so that the loss as a function of the sample is           *)
(*   beal_gauss_system_loss ka nu S tt w v t (a function on the type W of    *)
(*   the samples, used on the set beal_gauss_system_omega S v t).            *)
(* - beal_gauss_system_valid k ka i S is a predicate defined by the          *)
(*   conjunction of five conditions, like beal_gauss_core; the typing        *)
(*   beal_gauss_system k ka i S is not part of it. Inside the definition the *)
(*   quantifiers are over nu, X:idx->bool and tt:beal_gtrial with FINITE nu, *)
(*   FINITE X, ~(X = {}) and beal_gauss_trial ka nu X tt; the weights are    *)
(*   any w:idx->real (only their values on nu matter)                        *)
(*   and the scaled weights are \j. g * w j.                                 *)
(*   Places: v IN tr_arith_fin_place k; samples:                             *)
(*   s IN beal_gauss_system_omega S v t; bounded is beal_mean_bdd on that    *)
(*   set.                                                                    *)
(* - The product formula inequality (BEAL_GAUSS_SYSTEM_VALID_PF): V is a     *)
(*   finite subset of tr_arith_fin_place k; the weight of a place is         *)
(*   tr_arith_place_weight k (INR v); M and w1, w2 are functions on          *)
(*   K->complex (their values at the elements of complex_embeddings k        *)
(*   matter); the expectation over the embeddings is the sum over            *)
(*   complex_embeddings k divided by its cardinal (as in beal_gauss_core);   *)
(*   the sign copies are indexed by a finite nonempty set J:idx->bool, and   *)
(*   the signs are sn:idx->idx->bool (sign is a constant of HOL). The        *)
(*   hypothesis is beal_gauss_trial_arch, in which the radius and M are      *)
(*   evaluated at RESTRICTION (ring_carrier k) (\x. sg (i x)) for an         *)
(*   embedding sg (Beal/beal_gauss_trial.ml).                                *)
(* - BEAL_GAUSS_TRIAL_BODY and BEAL_GAUSS_TRIAL_BODY_SEP carry the typing: a *)
(*   valid trial on finite nu and X, a price model p and an arena into the   *)
(*   field of p. They rest on statements of the cone files and on            *)
(*   BEAL_GAUSS_TRIAL_LEG; BEAL_GAUSS_TENSOR_TRIALS_SUM_BODY is the same for *)
(*   the sum of the legs at their sites.                                     *)
(* - Inside the definition the sign copies are indexed in idx; for sign      *)
(*   copies indexed by a finite set of ANY type the statement is             *)
(*   BEAL_GAUSS_SYSTEM_VALID_PF_ANY, from BEAL_GAUSS_TRIAL_ARCH_REINDEX (the *)
(*   sign copies of beal_gauss_trial_arch may be reindexed along a           *)
(*   bijection).                                                             *)
(* Inputs: Beal/beal_cone_price.ml (beal_cone_body_cost; through it the      *)
(* cone files with beal_cone_body_view, beal_cone_leg_at_site,               *)
(* beal_cone_body_sep), Beal/beal_gauss_trial.ml (trials,                    *)
(* beal_gauss_trial_leg, beal_gauss_trial_arch, beal_gauss_trial_dim;        *)
(* through it Beal/beal_gauss_system.ml and Beal/beal_mean_basic.ml);        *)
(* ANT/complex_embeddings.ml and Tensor/tr_arith_place_defs.ml through the   *)
(* prelude.                                                                  *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 16 of the 20 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_cone_price.ml";;
needs "Beal/beal_gauss_trial.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The body and the price of a trial over an arena and a price.              *)
(* ------------------------------------------------------------------------- *)

let beal_gauss_trial_body = new_definition
 `beal_gauss_trial_body (ka:A ring) (nu:idx->bool) (tt:beal_gtrial)
                        (a:beal_arena) (p:beal_pmb) (w:idx->real) =
    beal_cone_body_add p (beal_gauss_trial_carrier tt)
      (beal_cone_body_view p (beal_gauss_trial_carrier tt)
                           (beal_gauss_trial_tap tt))
      (beal_cone_body_sum p (beal_gauss_trial_carrier tt)
         (beal_gauss_trial_s tt)
         (\s. beal_cone_leg_at_site p (beal_gauss_trial_carrier tt)
                (beal_gauss_trial_leg ka nu tt a p w s)
                (beal_gauss_trial_site tt s)))`;;

let beal_gauss_trial_price = new_definition
 `beal_gauss_trial_price (ka:A ring) (nu:idx->bool) (tt:beal_gtrial)
                         (a:beal_arena) (p:beal_pmb) (w:idx->real) =
    beal_cone_body_cost p (beal_gauss_trial_carrier tt)
      (beal_gauss_trial_body ka nu tt a p w) (beal_gauss_trial_env tt)`;;

(* ------------------------------------------------------------------------- *)
(* The cold price and the loss of a trial in a system.                       *)
(* ------------------------------------------------------------------------- *)

let beal_gauss_system_cold_price = new_definition
 `beal_gauss_system_cold_price (ka:A ring) (nu:idx->bool) (S:beal_gsys)
                               (tt:beal_gtrial) (w:idx->real) =
    beal_gauss_trial_price ka nu tt (beal_gauss_system_arena S)
                           (beal_gauss_system_cold S) w`;;

(* The loss (the arguments v, t of the sample set stand before the sample s) *)
let beal_gauss_system_loss = new_definition
 `beal_gauss_system_loss (ka:A ring) (nu:idx->bool) (S:beal_gsys)
                         (tt:beal_gtrial) (w:idx->real)
                         (v:K->bool) (t:real) (s:W) =
    beal_gauss_system_cold_price ka nu S tt w -
    beal_gauss_trial_price ka nu tt (beal_gauss_system_arena S)
                           (beal_gauss_system_lab S v t s) w`;;

(* The loss as a function of the sample                                      *)
let BEAL_GAUSS_EXISTENCE_LOSS = prove
 (`!(ka:A ring) nu (S:beal_gsys) (tt:beal_gtrial) w v t.
        beal_gauss_system_loss ka nu S tt w v t =
        \s. beal_gauss_system_cold_price ka nu S tt w -
            beal_gauss_trial_price ka nu tt (beal_gauss_system_arena S)
              (beal_gauss_system_lab S v t s) w`,
  REWRITE_TAC[FUN_EQ_THM; beal_gauss_system_loss]);;

(* ------------------------------------------------------------------------- *)
(* The valid systems: the conjunction of five conditions.                    *)
(* ------------------------------------------------------------------------- *)

let beal_gauss_system_valid = new_definition
 `beal_gauss_system_valid (k:K ring) (ka:A ring) (i:K->A) (S:beal_gsys) <=>
    (!nu X (tt:beal_gtrial) w g.
        FINITE nu /\ FINITE X /\ ~(X = {}) /\ beal_gauss_trial ka nu X tt /\
        &0 < g
        ==> beal_gauss_system_cold_price ka nu S (beal_gauss_trial_scale tt g)
                                         (\j. g * w j) =
            g * beal_gauss_system_cold_price ka nu S tt w) /\
    (!nu X (tt:beal_gtrial) w v t s.
        FINITE nu /\ FINITE X /\ ~(X = {}) /\ beal_gauss_trial ka nu X tt /\
        v IN tr_arith_fin_place k /\ &0 < t /\
        s IN beal_gauss_system_omega S v t
        ==> &0 <= beal_gauss_system_loss ka nu S tt w v t s) /\
    (!nu X (tt:beal_gtrial) w v t.
        FINITE nu /\ FINITE X /\ ~(X = {}) /\ beal_gauss_trial ka nu X tt /\
        v IN tr_arith_fin_place k /\ &0 < t
        ==> beal_mean_bdd (beal_gauss_system_omega S v t)
                          (beal_gauss_system_loss ka nu S tt w v t)) /\
    (!nu X (tt:beal_gtrial) v.
        FINITE nu /\ FINITE X /\ ~(X = {}) /\ beal_gauss_trial ka nu X tt /\
        v IN tr_arith_fin_place k
        ==> ?C. !w t. &0 < t
                      ==> beal_gauss_system_mean S v t
                            (beal_gauss_system_loss ka nu S tt w v t) <=
                          t * C) /\
    (!nu X (tt:beal_gtrial) w V t M w1 w2 q (J:idx->bool) sn.
        FINITE nu /\ FINITE X /\ ~(X = {}) /\ beal_gauss_trial ka nu X tt /\
        FINITE V /\ V SUBSET tr_arith_fin_place k /\ &0 < t /\ &0 <= q /\
        FINITE J /\ ~(J = {}) /\
        beal_gauss_trial_arch k ka nu J tt i
          (\sg j. (w1 sg j - w j + q * (w2 sg j - w j)) / t) M sn
        ==> sum V
             (\v. tr_arith_place_weight k (INR v) *
                  beal_gauss_system_mean S v t
                    (beal_gauss_system_loss ka nu S tt w v t)) <=
            sum (complex_embeddings k)
             (\sg. t * (M sg + beal_gauss_trial_dim tt) +
                   (beal_gauss_system_cold_price ka nu S tt (w1 sg) -
                    beal_gauss_system_cold_price ka nu S tt w) +
                   q * (beal_gauss_system_cold_price ka nu S tt (w2 sg) -
                        beal_gauss_system_cold_price ka nu S tt w)) /
            &(CARD (complex_embeddings k)))`;;

(* ------------------------------------------------------------------------- *)
(* The body of a trial.                                                      *)
(* ------------------------------------------------------------------------- *)

(* The body is a body over p on the set X of the trial                       *)
let BEAL_GAUSS_TRIAL_BODY = prove
 (`!(ka:A ring) nu X (tt:beal_gtrial) a (p:beal_pmb) w.
        beal_gauss_trial ka nu X tt /\ FINITE nu /\ FINITE X /\
        beal_cone_price_model p /\
        beal_gauss_arena ka (beal_cone_pm_ring p) a
        ==> beal_cone_body p X (beal_gauss_trial_body ka nu tt a p w)`,
  ASM_SMT_TAC[beal_gauss_trial_body; BEAL_GAUSS_TRIAL_CARRIER;
    BEAL_CONE_BODY_ADD; BEAL_CONE_BODY_VIEW; BEAL_GAUSS_TRIAL_TAP;
    BEAL_CONE_BODY_SUM; BEAL_GAUSS_TRIAL_FIN_S; BEAL_CONE_LEG_AT_SITE;
    BEAL_GAUSS_TRIAL_LEG]);;

let BEAL_GAUSS_TRIAL_BODY_SEP = prove
 (`!(ka:A ring) nu X (tt:beal_gtrial) a (p:beal_pmb) w.
        beal_gauss_trial ka nu X tt /\ FINITE nu /\ FINITE X /\
        beal_cone_price_model p /\
        beal_gauss_arena ka (beal_cone_pm_ring p) a
        ==> beal_cone_body_sep p X (beal_gauss_trial_body ka nu tt a p w)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_gauss_trial_body] THEN
  ASM_SMT_TAC[BEAL_GAUSS_TRIAL_CARRIER; BEAL_GAUSS_TRIAL_TAP;
    BEAL_CONE_BODY_SEP_ADD_RIGHT; BEAL_CONE_BODY_VIEW; BEAL_CONE_BODY_SUM;
    BEAL_GAUSS_TRIAL_FIN_S; BEAL_CONE_LEG_AT_SITE; BEAL_GAUSS_TRIAL_LEG;
    BEAL_CONE_BODY_SEP_VIEW; rh_view_separates; BEAL_GAUSS_TRIAL_SEP;
    RH_VIEW_REL_IN]);;

(* The sum of the legs of a trial at their sites is a body                   *)
let BEAL_GAUSS_TENSOR_TRIALS_SUM_BODY = prove
 (`!(ka:A ring) nu X (tt:beal_gtrial) a (p:beal_pmb) w.
        FINITE nu /\ beal_gauss_trial ka nu X tt /\
        beal_cone_price_model p /\
        beal_gauss_arena ka (beal_cone_pm_ring p) a
        ==> beal_cone_body p X
              (beal_cone_body_sum p X (beal_gauss_trial_s tt)
                 (\s. beal_cone_leg_at_site p X
                        (beal_gauss_trial_leg ka nu tt a p w s)
                        (beal_gauss_trial_site tt s)))`,
  ASM_SMT_TAC[BEAL_CONE_BODY_SUM; BEAL_GAUSS_TRIAL_FIN_S; BEAL_CONE_LEG_AT_SITE;
    BEAL_GAUSS_TRIAL_LEG]);;

(* ------------------------------------------------------------------------- *)
(* The conjuncts of beal_gauss_system_valid, as projections.                 *)
(* ------------------------------------------------------------------------- *)

let BEAL_GAUSS_SYSTEM_VALID_HOM = prove
 (`!(k:K ring) (ka:A ring) i (S:beal_gsys) nu X (tt:beal_gtrial) w g.
        beal_gauss_system_valid k ka i S /\
        FINITE nu /\ FINITE X /\ ~(X = {}) /\ beal_gauss_trial ka nu X tt /\
        &0 < g
        ==> beal_gauss_system_cold_price ka nu S (beal_gauss_trial_scale tt g)
                                         (\j. g * w j) =
            g * beal_gauss_system_cold_price ka nu S tt w`,
  ASM_SMT_TAC[beal_gauss_system_valid]);;

let BEAL_GAUSS_SYSTEM_VALID_NONNEG = prove
 (`!(k:K ring) (ka:A ring) i (S:beal_gsys) nu X (tt:beal_gtrial) w v t s.
        beal_gauss_system_valid k ka i S /\
        FINITE nu /\ FINITE X /\ ~(X = {}) /\ beal_gauss_trial ka nu X tt /\
        v IN tr_arith_fin_place k /\ &0 < t /\
        s IN beal_gauss_system_omega S v t
        ==> &0 <= beal_gauss_system_loss ka nu S tt w v t s`,
  ASM_SMT_TAC[beal_gauss_system_valid]);;

let BEAL_GAUSS_SYSTEM_VALID_BDD = prove
 (`!(k:K ring) (ka:A ring) i (S:beal_gsys) nu X (tt:beal_gtrial) w v t.
        beal_gauss_system_valid k ka i S /\
        FINITE nu /\ FINITE X /\ ~(X = {}) /\ beal_gauss_trial ka nu X tt /\
        v IN tr_arith_fin_place k /\ &0 < t
        ==> beal_mean_bdd (beal_gauss_system_omega S v t)
                          (beal_gauss_system_loss ka nu S tt w v t)`,
  ASM_SMT_TAC[beal_gauss_system_valid]);;

let BEAL_GAUSS_SYSTEM_VALID_BOUND = prove
 (`!(k:K ring) (ka:A ring) i (S:beal_gsys) nu X (tt:beal_gtrial) v.
        beal_gauss_system_valid k ka i S /\
        FINITE nu /\ FINITE X /\ ~(X = {}) /\ beal_gauss_trial ka nu X tt /\
        v IN tr_arith_fin_place k
        ==> ?C. !w t. &0 < t
                      ==> beal_gauss_system_mean S v t
                            (beal_gauss_system_loss ka nu S tt w v t) <=
                          t * C`,
  ASM_SMT_TAC[beal_gauss_system_valid]);;

(* The empirical product formula inequality (sign copies indexed by a finite *)
(* nonempty set of idx)                                                      *)
let BEAL_GAUSS_SYSTEM_VALID_PF = prove
 (`!(k:K ring) (ka:A ring) i (S:beal_gsys) nu X (tt:beal_gtrial) w V t M
    w1 w2 q (J:idx->bool) sn.
        beal_gauss_system_valid k ka i S /\
        FINITE nu /\ FINITE X /\ ~(X = {}) /\ beal_gauss_trial ka nu X tt /\
        FINITE V /\ V SUBSET tr_arith_fin_place k /\ &0 < t /\ &0 <= q /\
        FINITE J /\ ~(J = {}) /\
        beal_gauss_trial_arch k ka nu J tt i
          (\sg j. (w1 sg j - w j + q * (w2 sg j - w j)) / t) M sn
        ==> sum V
             (\v. tr_arith_place_weight k (INR v) *
                  beal_gauss_system_mean S v t
                    (beal_gauss_system_loss ka nu S tt w v t)) <=
            sum (complex_embeddings k)
             (\sg. t * (M sg + beal_gauss_trial_dim tt) +
                   (beal_gauss_system_cold_price ka nu S tt (w1 sg) -
                    beal_gauss_system_cold_price ka nu S tt w) +
                   q * (beal_gauss_system_cold_price ka nu S tt (w2 sg) -
                        beal_gauss_system_cold_price ka nu S tt w)) /
            &(CARD (complex_embeddings k))`,
  ASM_SIMP_TAC[beal_gauss_system_valid]);;

(* ------------------------------------------------------------------------- *)
(* Sign copies indexed by a set of any type.                                 *)
(* ------------------------------------------------------------------------- *)

(* The sign copies of beal_gauss_trial_arch may be reindexed along a         *)
(* bijection (it moves J to idx)                                             *)
let BEAL_GAUSS_TRIAL_ARCH_REINDEX = prove
 (`!(k:K ring) (ka:A ring) nu (J:Q->bool) (J':R->bool) (tt:beal_gtrial) i
    radius M sn e.
        FINITE J' /\ BIJ e J' J /\
        beal_gauss_trial_arch k ka nu J tt i radius M sn
        ==> beal_gauss_trial_arch k ka nu J' tt i radius M (\j. sn (e j))`,
  REWRITE_TAC[beal_gauss_trial_arch] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`sg:A->complex`; `z:idx->complex`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:Q->idx->real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\j:R. (b:Q->idx->real) (e j)` THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(!j. j IN J' ==> (e:R->Q) j IN J) /\
    (!x y. x IN J' /\ y IN J' /\ e x = e y ==> x = y) /\
    J = IMAGE e J'`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[BIJ; INJ; SURJ]) THEN ASM SET_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[SUM_IMAGE; CARD_IMAGE_INJ; o_DEF]);;

(* The product formula inequality for sign copies indexed by a finite        *)
(* nonempty set of any type                                                  *)
let BEAL_GAUSS_SYSTEM_VALID_PF_ANY = prove
 (`!(k:K ring) (ka:A ring) i (S:beal_gsys) nu X (tt:beal_gtrial) w V t M
    w1 w2 q (J:Q->bool) sn.
        beal_gauss_system_valid k ka i S /\
        FINITE nu /\ FINITE X /\ ~(X = {}) /\ beal_gauss_trial ka nu X tt /\
        FINITE V /\ V SUBSET tr_arith_fin_place k /\ &0 < t /\ &0 <= q /\
        FINITE J /\ ~(J = {}) /\
        beal_gauss_trial_arch k ka nu J tt i
          (\sg j. (w1 sg j - w j + q * (w2 sg j - w j)) / t) M sn
        ==> sum V
             (\v. tr_arith_place_weight k (INR v) *
                  beal_gauss_system_mean S v t
                    (beal_gauss_system_loss ka nu S tt w v t)) <=
            sum (complex_embeddings k)
             (\sg. t * (M sg + beal_gauss_trial_dim tt) +
                   (beal_gauss_system_cold_price ka nu S tt (w1 sg) -
                    beal_gauss_system_cold_price ka nu S tt w) +
                   q * (beal_gauss_system_cold_price ka nu S tt (w2 sg) -
                        beal_gauss_system_cold_price ka nu S tt w)) /
            &(CARD (complex_embeddings k))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `?c:Q->idx. !x y. x IN J /\ y IN J /\ c x = c y ==> x = y`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `J:Q->bool` FINITE_IMP_COUNTABLE) THEN
    ASM_REWRITE_TAC[COUNTABLE; ge_c; le_c; IN_UNIV] THEN
    DISCH_THEN(X_CHOOSE_THEN `f:Q->num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `\x:Q. Ixn (f x)` THEN
    REWRITE_TAC[injectivity "idx"] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_GAUSS_SYSTEM_VALID_PF THEN
  MAP_EVERY EXISTS_TAC
   [`i:K->A`; `X:idx->bool`; `IMAGE (c:Q->idx) J`;
    `\y:idx. (sn:Q->idx->bool) (@j. j IN J /\ (c:Q->idx) j = y)`] THEN
  ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY] THEN
  MATCH_MP_TAC BEAL_GAUSS_TRIAL_ARCH_REINDEX THEN
  EXISTS_TAC `J:Q->bool` THEN ASM_SIMP_TAC[FINITE_IMAGE] THEN
  SUBGOAL_THEN
   `!x. x IN J ==> (@j. j IN J /\ (c:Q->idx) j = c x) = x`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[BIJ; INJ; SURJ; FORALL_IN_IMAGE; IMP_CONJ;
              RIGHT_FORALL_IMP_THM] THEN
  ASM_SIMP_TAC[] THEN ASM SET_TAC[]);;

type_invention_error := false;;
