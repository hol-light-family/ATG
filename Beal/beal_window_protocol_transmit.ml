(* ========================================================================= *)
(* The transmission inequality of a protocol along a zoom: if the gap        *)
(* between the frozen and the warm quotes is near g v z + dues at every      *)
(* place of V, and the effect of the discount and of the correction beta on  *)
(* the frozen quote tracks a - offset, then the weighted means of g are at   *)
(* most a + kappa * fee.                                                     *)
(*                                                                           *)
(*   BEAL_WP_MUX_EVENTUALLY_PAYABLE  the penalties of the rigs of P are      *)
(*                                   payable for all sufficiently large tt   *)
(*   BEAL_WP_MUX_PASSAGE             the inequality with the mean of a over  *)
(*                                   the embeddings and the rate             *)
(*                                   beal_pp_rate alpha in place of the fee  *)
(*   BEAL_WP_MUX_TRANSMIT            the transmission inequality             *)
(*   BEAL_WP_MUX_PASSAGE_EPS         the passage eps -> 0                    *)
(*                                                                           *)
(* Encoding (that of Beal/beal_window_protocol_quote.ml,                     *)
(* Beal/beal_window_protocol_balance.ml and of                               *)
(* Beal/beal_power_price_zoom.ml).                                           *)
(* - The system and the zoom are S:beal_gsys, Q:beal_gzoom; that the system  *)
(*   is valid is beal_gauss_system_valid k ka e S; g is                      *)
(*   g:(K->bool)->ZT->real, used at z IN beal_gauss_zoom_z Q v kappa; that   *)
(*   g v is bounded is beal_mean_bdd (beal_gauss_zoom_z Q v kappa) (g v);    *)
(*   the mean is beal_gauss_zoom_mean Q v kappa; V is a finite set of finite *)
(*   places; the weight of the place v is tr_arith_place_weight k (INR v).   *)
(* - Near and tracks are beal_asym_near and beal_asym_tracks of              *)
(*   Beal/beal_window_protocol_near.ml along beal_gauss_zoom_u Q; for all    *)
(*   sufficiently large tt is eventually .. at_posinfinity; the differences  *)
(*   of quotes are written pointwise (\j. x j - y j), and functions of tt    *)
(*   as \tt j. ...                                                           *)
(* - The quotes are those at h = &1, with the zero families \s. &0 and       *)
(*   \s n. &0, and live = T; the quantifier over the embeddings is over      *)
(*   sg IN complex_embeddings k (the form of BEAL_PP_PF); a is a function    *)
(*   a:(K->complex)->real in BEAL_WP_MUX_PASSAGE and a real in               *)
(*   BEAL_WP_MUX_TRANSMIT.                                                   *)
(* - Payability is beal_pp_payable, with the sequence of rigs                *)
(*   \n. beal_wp_mux_rig .. (&n) and the masses beal_wp_mux_weight P.        *)
(* - The penalty bound and the cost laws: the file needs                     *)
(*   Beal/beal_degree_penalty.ml and Beal/beal_cone.ml.                      *)
(*   BEAL_WP_MUX_EVENTUALLY_PAYABLE rests on the penalty bound through       *)
(*   BEAL_PP_PAYABLE; BEAL_WP_MUX_PASSAGE and BEAL_WP_MUX_TRANSMIT also on   *)
(*   the cost laws through BEAL_PP_PF.                                       *)
(* - Typing hypotheses are explicit (as in the files below). The argument v0 *)
(*   of BEAL_WP_MUX_PASSAGE and BEAL_WP_MUX_TRANSMIT is a place,             *)
(*   v0 IN tr_arith_fin_place k, used only to apply                          *)
(*   BEAL_WP_MUX_EVENTUALLY_PAYABLE.                                         *)
(* Inputs: Beal/beal_window_protocol_balance.ml (BEAL_WP_MUX_PAYABLE,        *)
(* BEAL_WP_MUX_SHIFT, beal_wp_mux_dues, beal_wp_mux_offset,                  *)
(* beal_wp_mux_beta), Beal/beal_window_protocol_quote.ml                     *)
(* (beal_wp_mux_frozen, beal_wp_mux_warm, BEAL_WP_MUX_RIG_SEQ),              *)
(* Beal/beal_window_protocol_near.ml, Beal/beal_power_price_loss.ml          *)
(* (BEAL_PP_PAYABLE; with Beal/beal_power_price_zoom.ml: BEAL_PP_PF),        *)
(* Beal/beal_window_protocol_rms.ml (BEAL_WP_MUX_RMS_RIG),                   *)
(* Beal/beal_sensor_power_sensors.ml (BEAL_WP_MUX_RIG_TYPED,                 *)
(* _TENDS_LOG_CARD, _HEIGHT_POS, _FLOOR_SCORE_POS,                           *)
(* _EVENTUALLY_FLOOR_SCORE_LT), Beal/beal_window_protocol_fee.ml             *)
(* (BEAL_WP_MUX_WEIGHT_POS); Beal/beal_degree_penalty.ml (the penalty        *)
(* bound) and Beal/beal_cone.ml (the cost laws).                             *)
(* Proofs. BEAL_WP_MUX_EVENTUALLY_PAYABLE from BEAL_PP_PAYABLE;              *)
(* BEAL_WP_MUX_TRANSMIT from BEAL_WP_MUX_PASSAGE and BEAL_WP_MUX_PAYABLE.    *)
(* BEAL_WP_MUX_PASSAGE: for eps > 0 one tt serves the eventual facts         *)
(* (payable, the hypotheses on g over the finite V and on a over the         *)
(* finitely many embeddings: RH_PRICE_LIMIT_FORALL of                        *)
(* Tensor/rh_price_limit.ml), and                                            *)
(* BEAL_PP_PF is applied to g v z - eps and a sg + eps                       *)
(* (BEAL_ASYM_NEAR_LOWER, BEAL_ASYM_NEAR_UPPER, BEAL_WP_MUX_SHIFT, _RMS_RIG, *)
(* _RIG_SEQ, _TENDS_LOG_CARD along n |-> &n); the passage eps -> 0 is the    *)
(* lemma BEAL_WP_MUX_PASSAGE_EPS (no limit, and no sign condition on the     *)
(* weights of the places).                                                   *)
(* Arithmetic priority: real. Every index binder is annotated.               *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_window_protocol_balance.ml";;
needs "Beal/beal_window_protocol_quote.ml";;
needs "Beal/beal_window_protocol_near.ml";;
needs "Beal/beal_power_price_loss.ml";;
needs "Beal/beal_degree_penalty.ml";;
needs "Beal/beal_cone.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* The penalties of the rigs of a protocol are payable for all sufficiently  *)
(* large tt (uses the penalty bound)                                         *)
let BEAL_WP_MUX_EVENTUALLY_PAYABLE = prove
 (`!(k:K ring) (ka:A ring) A J D (N:num) P e (S:beal_gsys) (Q:beal_gzoom) v.
        beal_wp_mux k A J D N P /\
        FINITE (beal_cone_env_carrier A) /\ ~(beal_cone_env_carrier A = {}) /\
        FINITE J /\ FINITE D /\
        algebraically_closed_field ka /\ ring_char ka = 0 /\
        beal_gauss_system k ka e S /\ beal_gauss_zoom k S Q /\
        beal_gauss_system_valid k ka e S /\ v IN tr_arith_fin_place k
        ==> eventually
              (\tt. beal_pp_payable ka D (beal_wp_mux_term N P) S Q
                      (\n:num. beal_wp_mux_rig k ka A J D N P e (&1) tt T (&n))
                      (beal_wp_mux_score P (&1) tt (\s. &0) (\s (n:num). &0))
                      (beal_wp_mux_weight P))
              at_posinfinity`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_GAUSS_SYSTEM_BASE) THEN
  MP_TAC(ISPECL
   [`D:idx->bool`; `N:num`; `P:beal_wp_mux`; `&1`; `(\s. &0):idx->real`;
    `(\s n. &0):idx->num->real`] BEAL_WP_MUX_EVENTUALLY_FLOOR_SCORE_LT) THEN
  ASM_REWRITE_TAC[REAL_LT_01] THEN
  SUBGOAL_THEN `eventually (\tt. &0 < tt) at_posinfinity` MP_TAC THENL
   [REWRITE_TAC[EVENTUALLY_AT_POSINFINITY] THEN EXISTS_TAC `&1` THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `tt:real` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(INST [`&1`,`h:real`; `T`,`live:bool`]
    (SPEC_ALL BEAL_WP_MUX_RIG_SEQ)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC BEAL_PP_PAYABLE THEN MAP_EVERY EXISTS_TAC [`k:K ring`; `e:K->A`;
    `\n:num. beal_wp_mux_assign A J D N (P:beal_wp_mux) (&n)`; `v:K->bool`;
    `beal_wp_mux_sector (P:beal_wp_mux)`; `\s:idx. beal_wp_mux_height (&1) tt`;
    `\s:idx. beal_wp_mux_floor_score (P:beal_wp_mux) (&1) tt s`] THEN
  ASM_SIMP_TAC[BEAL_WP_MUX_RIG_CLAUSES; BEAL_WP_MUX_WEIGHT_POS;
    BEAL_WP_MUX_HEIGHT_POS; BEAL_WP_MUX_FLOOR_SCORE_POS; REAL_LT_01] THEN
  CONJ_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC BEAL_WP_MUX_RIG_TYPED THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `s:idx` THEN DISCH_TAC THEN
  REWRITE_TAC[beal_wp_mux_floor_score; beal_wp_mux_weight;
              beal_wp_mux_sector] THEN
  MP_TAC(SPECL [`&1`; `tt:real`] BEAL_WP_MUX_HEIGHT_POS) THEN
  ASM_REWRITE_TAC[REAL_LT_01] THEN
  MP_TAC(SPEC `beal_wp_mux_base (P:beal_wp_mux) s` BEAL_BAND_POS) THEN
  CONV_TAC REAL_FIELD);;

(* Support for BEAL_WP_MUX_PASSAGE: the passage eps -> 0 without a limit;   *)
(* w is the sum of the weights of the places of V, and nothing is asked of  *)
(* its sign                                                                 *)
let BEAL_WP_MUX_PASSAGE_EPS = prove
 (`!x y w. (!eps. &0 < eps ==> x - eps * w <= y + eps) ==> x <= y`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LIB_PF_LE_EPS_MUL THEN
  EXISTS_TAC `abs w + &1` THEN
  CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN
  MP_TAC(SPECL [`e:real`; `w:real`; `abs w`] REAL_LE_LMUL) THEN
  ASM_REAL_ARITH_TAC);;

(* The inequality with the mean of a over the embeddings and the rate        *)
(* beal_pp_rate alpha (uses the penalty bound and the cost laws)             *)
let BEAL_WP_MUX_PASSAGE = prove
 (`!(k:K ring) (ka:A ring) A J D (N:num) P e (S:beal_gsys) (Q:beal_gzoom)
    v0 V kappa alpha (g:(K->bool)->ZT->real) a.
        beal_wp_mux k A J D N P /\
        FINITE (beal_cone_env_carrier A) /\ ~(beal_cone_env_carrier A = {}) /\
        FINITE J /\ FINITE D /\
        algebraically_closed_field ka /\ ring_char ka = 0 /\
        beal_gauss_system k ka e S /\ beal_gauss_zoom k S Q /\
        beal_gauss_system_valid k ka e S /\ v0 IN tr_arith_fin_place k /\
        FINITE V /\ V SUBSET tr_arith_fin_place k /\ &0 < kappa /\
        (!v. v IN V ==> beal_mean_bdd (beal_gauss_zoom_z Q v kappa) (g v)) /\
        (!v eps.
            v IN V /\ &0 < eps
            ==> eventually
                  (\tt. !z. z IN beal_gauss_zoom_z Q v kappa
                            ==> beal_asym_near (beal_gauss_zoom_u Q)
                                  (\j. beal_wp_mux_frozen k ka A J D N P (&1)
                                         (\s. &0) (\s (n:num). &0) T e S Q tt j -
                                       beal_wp_mux_warm k ka A J D N P (&1)
                                         (\s. &0) (\s (n:num). &0) T e S Q
                                         v kappa z tt j)
                                  (g v z) eps)
                  at_posinfinity) /\
        (!sg. sg IN complex_embeddings k
              ==> beal_asym_tracks (beal_gauss_zoom_u Q)
                    (\tt j. beal_wp_mux_frozen k ka A J D N P (&1)
                              (beal_wp_mux_discount P kappa)
                              (beal_wp_mux_beta k A N P kappa alpha sg)
                              T e S Q tt j -
                            beal_wp_mux_frozen k ka A J D N P (&1)
                              (\s. &0) (\s (n:num). &0) T e S Q tt j)
                    (a sg))
        ==> sum V (\v. tr_arith_place_weight k (INR v) *
                       beal_gauss_zoom_mean Q v kappa (g v)) <=
            sum (complex_embeddings k) (\sg. a sg) /
            &(CARD (complex_embeddings k)) +
            kappa * sum D (\i. beal_wp_mux_weight P i * beal_pp_rate alpha)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_asym_tracks; RIGHT_IMP_FORALL_THM; IMP_IMP; CONJ_ASSOC] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "h2")) (LABEL_TAC "h3")) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_GAUSS_SYSTEM_BASE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_GAUSS_SYSTEM_NUMBER_FIELD) THEN
  SUBGOAL_THEN
   `FINITE (complex_embeddings (k:K ring)) /\
    ~(complex_embeddings k = {})`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS; COMPLEX_EMBEDDINGS_NONEMPTY];
    ALL_TAC] THEN
  REWRITE_TAC[ETA_AX] THEN
  ABBREV_TAC
   `rr = sum D (\i. beal_wp_mux_weight (P:beal_wp_mux) i *
                    beal_pp_rate alpha)` THEN
  ABBREV_TAC
   `y0 = sum (complex_embeddings (k:K ring)) (a:(K->complex)->real)` THEN
  ABBREV_TAC
   `x0 = sum V (\v. tr_arith_place_weight (k:K ring) (INR v) *
                    beal_gauss_zoom_mean (Q:beal_gzoom) v kappa
                      ((g:(K->bool)->ZT->real) v))` THEN
  ABBREV_TAC
   `w0 = sum V (\v:K->bool. tr_arith_place_weight (k:K ring) (INR v))` THEN
  MATCH_MP_TAC BEAL_WP_MUX_PASSAGE_EPS THEN EXISTS_TAC `w0:real` THEN
  X_GEN_TAC `eps:real` THEN DISCH_TAC THEN
  MP_TAC(INST [`v0:K->bool`,`v:K->bool`]
    (SPEC_ALL BEAL_WP_MUX_EVENTUALLY_PAYABLE)) THEN
  MAP_EVERY (fun l -> USE_THEN l (MP_TAC o
      MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ_ALT] RH_PRICE_LIMIT_FORALL) o
      REWRITE_RULE[ASSUME `&0 < eps`] o SPEC `eps:real` o
      ONCE_REWRITE_RULE[SWAP_FORALL_THM])) ["h2"; "h3"] THEN
  ASM_REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
  REWRITE_TAC[EVENTUALLY_AT_POSINFINITY] THEN
  DISCH_THEN(X_CHOOSE_THEN `tt:real` (MP_TAC o SPEC `tt:real`)) THEN
  REWRITE_TAC[real_ge; REAL_LE_REFL] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (LABEL_TAC "e3") (LABEL_TAC "e2")) (LABEL_TAC "e1")) THEN
  MP_TAC(INST [`&1`,`h:real`; `T`,`live:bool`]
    (SPEC_ALL BEAL_WP_MUX_RIG_SEQ)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:K ring`; `ka:A ring`; `e:K->A`; `S:beal_gsys`; `Q:beal_gzoom`;
    `\n:num. beal_wp_mux_assign A J D N (P:beal_wp_mux) (&n)`;
    `D:idx->bool`; `beal_wp_mux_term N (P:beal_wp_mux)`;
    `\n:num. beal_wp_mux_rig (k:K ring) (ka:A ring) A J D N P e (&1) tt T
                            (&n)`;
    `beal_wp_mux_score (P:beal_wp_mux) (&1) tt (\s. &0) (\s (n:num). &0)`;
    `beal_wp_mux_weight (P:beal_wp_mux)`;
    `beal_wp_mux_radius (k:K ring) A N P`;
    `V:(K->bool)->bool`; `kappa:real`; `alpha:real`;
    `\(v:K->bool) (z:ZT). (g:(K->bool)->ZT->real) v z - eps`;
    `\sg:K->complex. (a:(K->complex)->real) sg + eps`]
   BEAL_PP_PF) THEN
  ASM_REWRITE_TAC[BEAL_WP_MUX_WEIGHT_POS; BEAL_WP_MUX_SHIFT] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[BEAL_WP_MUX_TENDS_LOG_CARD; REALLIM_POSINFINITY_SEQUENTIALLY];
      GEN_TAC THEN MATCH_MP_TAC BEAL_WP_MUX_RMS_RIG THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[BEAL_MEAN_BDD_SUB; BEAL_MEAN_BDD_CONST; ETA_AX];
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      REMOVE_THEN "e2" (MP_TAC o SPEC `v:K->bool`) THEN
      ASM_SIMP_TAC[BEAL_ASYM_NEAR_LOWER; beal_wp_mux_frozen; beal_wp_mux_warm];
      X_GEN_TAC `sg:K->complex` THEN DISCH_TAC THEN
      REMOVE_THEN "e3" (MP_TAC o SPEC `sg:K->complex`) THEN
      ASM_SIMP_TAC[BEAL_ASYM_NEAR_UPPER; beal_wp_mux_frozen]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sum V (\v. tr_arith_place_weight (k:K ring) (INR v) *
               beal_gauss_zoom_mean (Q:beal_gzoom) v kappa
                 (\z:ZT. (g:(K->bool)->ZT->real) v z - eps)) =
    x0 - eps * w0`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `sum V (\v. tr_arith_place_weight (k:K ring) (INR v) *
                 beal_gauss_zoom_mean (Q:beal_gzoom) v kappa
                   ((g:(K->bool)->ZT->real) v) -
                 eps * tr_arith_place_weight k (INR v))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `v:K->bool` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      MP_TAC(SPEC_ALL BEAL_GAUSS_ZOOM_MEAN) THEN ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
        SIMP_TAC[BEAL_MEAN_SUB; BEAL_MEAN_CONST; ETA_AX] THEN REAL_ARITH_TAC];
      ASM_SIMP_TAC[SUM_SUB; SUM_LMUL]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SUM_ADD; SUM_CONST; REAL_OF_NUM_EQ; CARD_EQ_0;
    REAL_FIELD `~(c = &0) ==> (y + c * e) / c = y / c + e`] THEN
  REAL_ARITH_TAC);;

(* The transmission inequality (uses the penalty bound and the cost laws) *)
let BEAL_WP_MUX_TRANSMIT = prove
 (`!(k:K ring) (ka:A ring) A J D (N:num) P e (S:beal_gsys) (Q:beal_gzoom)
    v0 V kappa (g:(K->bool)->ZT->real) a.
        beal_wp_mux k A J D N P /\
        FINITE (beal_cone_env_carrier A) /\ ~(beal_cone_env_carrier A = {}) /\
        FINITE J /\ FINITE D /\
        algebraically_closed_field ka /\ ring_char ka = 0 /\
        beal_gauss_system k ka e S /\ beal_gauss_zoom k S Q /\
        beal_gauss_system_valid k ka e S /\ v0 IN tr_arith_fin_place k /\
        FINITE V /\ V SUBSET tr_arith_fin_place k /\
        beal_wp_mux_covered k D P V /\ &0 < kappa /\
        (!v. v IN V ==> beal_mean_bdd (beal_gauss_zoom_z Q v kappa) (g v)) /\
        (!v eps.
            v IN V /\ &0 < eps
            ==> eventually
                  (\tt. !z. z IN beal_gauss_zoom_z Q v kappa
                            ==> beal_asym_near (beal_gauss_zoom_u Q)
                                  (\j. beal_wp_mux_frozen k ka A J D N P (&1)
                                         (\s. &0) (\s (n:num). &0) T e S Q tt j -
                                       beal_wp_mux_warm k ka A J D N P (&1)
                                         (\s. &0) (\s (n:num). &0) T e S Q
                                         v kappa z tt j)
                                  (g v z + beal_wp_mux_dues k D P kappa v) eps)
                  at_posinfinity) /\
        (!alpha sg.
            sg IN complex_embeddings k
            ==> beal_asym_tracks (beal_gauss_zoom_u Q)
                  (\tt j. beal_wp_mux_frozen k ka A J D N P (&1)
                            (beal_wp_mux_discount P kappa)
                            (beal_wp_mux_beta k A N P kappa alpha sg)
                            T e S Q tt j -
                          beal_wp_mux_frozen k ka A J D N P (&1)
                            (\s. &0) (\s (n:num). &0) T e S Q tt j)
                  (a - beal_wp_mux_offset k A D N P kappa alpha sg))
        ==> sum V (\v. tr_arith_place_weight k (INR v) *
                       beal_gauss_zoom_mean Q v kappa (g v)) <=
            a + kappa * beal_wp_mux_fee k A D P`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_GAUSS_SYSTEM_NUMBER_FIELD) THEN
  MATCH_MP_TAC BEAL_WP_MUX_PAYABLE THEN
  MAP_EVERY EXISTS_TAC [`J:idx->bool`; `N:num`] THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `alpha:real` THEN
  MP_TAC(INST
   [`\(v:K->bool) (z:ZT). (g:(K->bool)->ZT->real) v z +
                          beal_wp_mux_dues (k:K ring) D P kappa v`,
    `g:(K->bool)->ZT->real`;
    `\sg:K->complex. a - beal_wp_mux_offset (k:K ring) A D N P kappa alpha sg`,
    `a:(K->complex)->real`] (SPEC_ALL BEAL_WP_MUX_PASSAGE)) THEN
  ASM_SIMP_TAC[] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_MEAN_BDD_ADD; BEAL_MEAN_BDD_CONST; ETA_AX];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `v:K->bool` THEN DISCH_TAC THEN
  ASM_SMT_TAC[BEAL_GAUSS_ZOOM_MEAN; BEAL_MEAN_ADD; BEAL_MEAN_CONST]);;

type_invention_error := false;;
