(* ========================================================================= *)
(* The candidate pricing frame of a zoom: the mean of a family of test       *)
(* prices, the cold and thermal laboratories of a zoom at all scales (the    *)
(* pool), the frame whose cold price is the factor mean of the frozen        *)
(* laboratories and whose warm prices are the factor mean of the thermal     *)
(* bills, the product formula gap, and the criterion for the frame to be OK  *)
(* at a test in terms of scale-by-scale costs.                               *)
(*                                                                           *)
(*   beal_wp_test_price_mean p b         the mean of the family b of test    *)
(*                                       prices                              *)
(*   beal_wp_pool_frozen k i S Q v0 g    the cold laboratory at scale g      *)
(*   beal_wp_pool_scaled_warm k i S Q v kappa g z                            *)
(*                                       the thermal laboratory at scale g   *)
(*   beal_wp_pool_thermal k i S Q v kappa g                                  *)
(*                                       the thermal bill at scale g         *)
(*   beal_wp_pool_frame k i S Q v0       the frame                           *)
(*   beal_wp_pool_gap k i S Q v0 A t s kappa g                               *)
(*                                       the product formula gap for a test, *)
(*                                       before fee                          *)
(*   BEAL_WP_TEST_PRICE_MEAN_COST        the value of the mean at a test     *)
(*   BEAL_WP_TEST_PRICE_AFF_MEAN_EQ      an affine expression at the mean is *)
(*                                       the mean of its values              *)
(*   BEAL_WP_TEST_PRICE_COST_BDD, _COST_BDD_OF_LAWS                          *)
(*                                       the prices of a test in a family    *)
(*                                       are bounded                         *)
(*   BEAL_WP_TEST_PRICE_AFF_BDD          so are the values of an affine      *)
(*                                       expression                          *)
(*   BEAL_WP_TEST_PRICE_MEAN_TRANSFER    transfer from the family to its     *)
(*                                       mean                                *)
(*   BEAL_WP_TEST_PRICE_MEAN_AT          beal_wp_test_price_at for the mean  *)
(*   BEAL_WP_POOL_FROZEN, _SCALED_WARM   scaled models at (v0, 0) and        *)
(*                                       (v, kappa)                          *)
(*   BEAL_WP_POOL_THERMAL_AT             beal_wp_test_price_at for the       *)
(*                                       thermal bill                        *)
(*   BEAL_WP_POOL_FRAME_CLAUSES          the components of the frame         *)
(*   BEAL_WP_POOL_FRAME                  the frame is a frame                *)
(*   BEAL_WP_POOL_GAP_BDD                the gap is bounded on the factors   *)
(*   BEAL_WP_POOL_C_COST, _W_COST        the cold and warm prices of the     *)
(*                                       frame at a test                     *)
(*   BEAL_WP_POOL_OK                     the criterion on scale-by-scale     *)
(*                                       costs                               *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - A mean is p:(Y->real)->real on a set s:Y->bool (beal_mean s p,          *)
(*   Beal/beal_mean_basic.ml); a family of test prices is                    *)
(*   b:Y->beal_wp_test_price, used on s only; its range, the oracle set of   *)
(*   beal_wp_test_price_transfer (Beal/beal_window_price_test_price.ml), is  *)
(*   written with the binder list: {b i | i | i IN s}. The factors are the   *)
(*   set beal_wp_factor of the positive reals, a factor is g:real with       *)
(*   &0 < g, and the factor mean is beal_wp_factor_mean                      *)
(*   (Beal/beal_window_price_factors.ml).                                    *)
(* - The Gauss system and its zoom are S:beal_gsys and Q:beal_gzoom with     *)
(*   beal_gauss_system k ka i S, beal_gauss_zoom k S Q, i:K->A the embedding *)
(*   of k into the field ka:A ring with ring_char ka = 0 and                 *)
(*   algebraically_closed_field ka; a thermal sample is z:ZT with            *)
(*   z IN beal_gauss_zoom_z Q v kappa. The definitions take k, i, S, Q       *)
(*   first, as beal_gauss_zoom_cold_lab does; &0 < kappa and &0 < g are      *)
(*   hypotheses of the statements, and kappa is an explicit argument.        *)
(* - The types of the scaled models. Every scaled model that this file       *)
(*   builds (beal_wp_pool_frozen, beal_wp_pool_scaled_warm) is a beal_sm     *)
(*   with the arena type B of the Gauss system S and the outer index type J  *)
(*   of the zoom Q (Beal/beal_gauss_local_model.ml; beal_sm_scale keeps      *)
(*   both). So the frame of the pool has the type beal_wp_frame at I := J,   *)
(*   and the predicate in BEAL_WP_POOL_THERMAL_AT and in the condition       *)
(*   BEAL_WP_FRAME_WARM of the frame is beal_wp_test_price_at (:B) (:J):     *)
(*   simulation by the scaled models of exactly these two types. The         *)
(*   statements on beal_wp_test_price_mean are polymorphic in the phantom    *)
(*   types (:B) (:I).                                                        *)
(* - The frame is the literal tuple (C,W,v0,lab) of                          *)
(*   Beal/beal_window_price_frame.ml, lab the set of the frozen laboratories *)
(*   at all scales; the warm price is a conditional on &0 < kappa.           *)
(* - The profile laws: the statements have the typing only, and the file     *)
(*   needs Beal/beal_profile_existence.ml. The laws enter only through       *)
(*   BEAL_WP_TEST_PRICE_COST_BDD, which is                                   *)
(*   BEAL_WP_TEST_PRICE_COST_BDD_OF_LAWS (the window laws of the scaled      *)
(*   models as a hypothesis) with BEAL_PROFILES_LAWS; the theorems that use  *)
(*   them are proved from BEAL_WP_TEST_PRICE_COST_BDD as stated.             *)
(* - The weight of a finite place v is tr_arith_place_weight k (INR v); a    *)
(*   finite set of finite places is s with FINITE s /\ s SUBSET              *)
(*   tr_arith_fin_place k (as in Beal/beal_window_price_system.ml).          *)
(* - BEAL_WP_TEST_PRICE_COST_BDD, _AFF_BDD, _MEAN_TRANSFER, _MEAN_AT: the    *)
(*   hypothesis beal_wp_test_price_at (:B) (:I) k (b i) v kappa is asked on  *)
(*   the set s of the mean only.                                             *)
(* - BEAL_WP_POOL_OK: the hypotheses for the four properties of              *)
(*   beal_wp_frame_ok (same, hom, dom, pf: BEAL_WP_FRAME_OK_SAME, _OK_HOM,   *)
(*   _OK_DOM, _OK_PF) quantify over g with &0 < g, over finite places v,     *)
(*   over z in the thermal samples, over finite sets s of finite places.     *)
(* Inputs: Beal/beal_window_price_price.ml                                   *)
(* (BEAL_WP_TEST_PRICE_AT_COST_NONNEG, _COST_LE_OF_UB, _COST_ZERO; through   *)
(* it Beal/beal_window_price_standard.ml: BEAL_WP_TEST_EXISTS_UB),           *)
(* Beal/beal_window_price_frame.ml (beal_wp_frame, beal_wp_frame_ok; through *)
(* it Beal/beal_window_price_system.ml: beal_wp_test_price_at,               *)
(* BEAL_SM_TEST_PRICE_AT), Beal/beal_window_price_factors.ml                 *)
(* (beal_wp_factor, beal_wp_factor_mean), Beal/beal_gauss_local_model.ml     *)
(* (beal_gauss_zoom_cold_lab, beal_gauss_zoom_thermal_lab, beal_sm_scale     *)
(* with their typing; through it Beal/beal_gauss_system.ml:                  *)
(* beal_gauss_zoom_mean, beal_gauss_zoom_z); Beal/beal_mean_basic.ml         *)
(* (through these); the profile laws (Beal/beal_profile_existence.ml).       *)
(* Proof of BEAL_WP_POOL_OK: unfold beal_wp_frame_ok with                    *)
(* BEAL_WP_POOL_C_COST and BEAL_WP_POOL_FRAME_CLAUSES; same: BEAL_MEAN_LOCAL *)
(* on beal_wp_factor and BEAL_MEAN_CONST; hom: BEAL_MEAN_LOCAL and           *)
(* BEAL_MEAN_MUL; dom: BEAL_WP_POOL_W_COST, BEAL_MEAN_MONO with              *)
(* BEAL_WP_TEST_PRICE_COST_BDD (BEAL_WP_POOL_THERMAL_AT; the frozen prices   *)
(* as in the proof of BEAL_WP_POOL_GAP_BDD), then BEAL_MEAN_LE_CONST for the *)
(* mean of the zoom; pf: unfold beal_wp_pool_gap, BEAL_MEAN_SUB,             *)
(* BEAL_MEAN_SUM, BEAL_MEAN_MUL, then linear arithmetic.                     *)
(* Arithmetic priority: real. No natural-number binder in the file.          *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_window_price_price.ml";;
needs "Beal/beal_window_price_frame.ml";;
needs "Beal/beal_window_price_factors.ml";;
needs "Beal/beal_gauss_local_model.ml";;
needs "Beal/beal_profile_existence.ml";;     (* the profile laws *)
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The mean of a family of test prices.                                      *)
(* ------------------------------------------------------------------------- *)

let beal_wp_test_price_mean = new_definition
 `beal_wp_test_price_mean (p:(Y->real)->real) (b:Y->beal_wp_test_price) =
    ((\A t. p (\i. b i A t)):beal_wp_test_price)`;;

(* The value of the mean at an environment and a test *)
let BEAL_WP_TEST_PRICE_MEAN_COST = prove
 (`!(p:(Y->real)->real) (b:Y->beal_wp_test_price) A t.
        beal_wp_test_price_mean p b A t = p (\i. b i A t)`,
  REWRITE_TAC[beal_wp_test_price_mean]);;

let BEAL_WP_TEST_PRICE_AFF_MEAN_EQ = prove
 (`!(k:K ring) (s:Y->bool) p b f.
        beal_mean s p /\ beal_wp_test_price_aff k f
        ==> f (beal_wp_test_price_mean p b) = p (\i. f (b i))`,
  REPLICATE_TAC 4 GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [beal_mean]) THEN
  MATCH_MP_TAC BEAL_WP_TEST_PRICE_AFF_INDUCT THEN
  ASM_SIMP_TAC[BEAL_WP_TEST_PRICE_MEAN_COST]);;

(* BEAL_WP_TEST_PRICE_COST_BDD with the window laws as a hypothesis (from    *)
(* BEAL_WP_TEST_EXISTS_UB, BEAL_WP_TEST_PRICE_AT_COST_NONNEG,                *)
(* _COST_LE_OF_UB, _COST_ZERO)                                               *)
let BEAL_WP_TEST_PRICE_COST_BDD_OF_LAWS = prove
 (`!(k:K ring) (s:Y->bool) b v kappa A t.
        (!Z:beal_sm. beal_sm_scaled_model k v kappa Z
                     ==> beal_sm_window_laws k v kappa Z) /\
        (!i. i IN s ==> beal_wp_test_price_at (:B) (:I) k (b i) v kappa) /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        beal_wp_test k A t
        ==> beal_mean_bdd s (\i. b i A t)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_WP_TEST_EXISTS_UB) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `c:real`) THEN
  MATCH_MP_TAC BEAL_MEAN_BDD_OF_INTERVAL THEN
  MAP_EVERY EXISTS_TAC [`&0`; `c:real`] THEN
  CONJ_TAC THEN ASM_SMT_TAC[BEAL_WP_TEST_PRICE_AT_COST_NONNEG;
    BEAL_WP_TEST_PRICE_AT_COST_LE_OF_UB; BEAL_WP_TEST_PRICE_AT_COST_ZERO;
    BEAL_WP_TEST_ZERO; BEAL_WP_TEST_READ_ZERO]);;

(* The prices of a test in a family are bounded (uses the profile laws) *)
let BEAL_WP_TEST_PRICE_COST_BDD = prove
 (`!(k:K ring) (s:Y->bool) b v kappa A t.
        (!i. i IN s ==> beal_wp_test_price_at (:B) (:I) k (b i) v kappa) /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        beal_wp_test k A t
        ==> beal_mean_bdd s (\i. b i A t)`,
  ASM_SMT_TAC[BEAL_WP_TEST_PRICE_COST_BDD_OF_LAWS; BEAL_PROFILES_LAWS]);;

let BEAL_WP_TEST_PRICE_AFF_BDD = prove
 (`!(k:K ring) (s:Y->bool) b v kappa f.
        beal_wp_test_price_aff k f /\
        (!i. i IN s ==> beal_wp_test_price_at (:B) (:I) k (b i) v kappa)
        ==> beal_mean_bdd s (\i. f (b i))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  SPEC_TAC(`f:beal_wp_test_price->real`,`f:beal_wp_test_price->real`) THEN
  MATCH_MP_TAC BEAL_WP_TEST_PRICE_AFF_INDUCT THEN REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[BEAL_MEAN_BDD_CONST];
    ASM_SMT_TAC[BEAL_WP_TEST_PRICE_COST_BDD];
    ASM_SMT_TAC[BEAL_MEAN_BDD_ADD];
    ASM_SMT_TAC[BEAL_MEAN_BDD_SMUL]]);;

let BEAL_WP_TEST_PRICE_MEAN_TRANSFER = prove
 (`!(k:K ring) (s:Y->bool) p b v kappa.
        beal_mean s p /\
        (!i. i IN s ==> beal_wp_test_price_at (:B) (:I) k (b i) v kappa)
        ==> beal_wp_test_price_transfer k (beal_wp_test_price_mean p b)
              {b i | i | i IN s}`,
  ASM_SMT_TAC[beal_wp_test_price_transfer; BEAL_WP_TEST_PRICE_AFF_MEAN_EQ;
    BEAL_MEAN_MONO; BEAL_WP_TEST_PRICE_AFF_BDD]);;

let BEAL_WP_TEST_PRICE_MEAN_AT = prove
 (`!(k:K ring) (s:Y->bool) p b v kappa.
        beal_mean s p /\
        (!i. i IN s ==> beal_wp_test_price_at (:B) (:I) k (b i) v kappa)
        ==> beal_wp_test_price_at (:B) (:I) k
              (beal_wp_test_price_mean p b) v kappa`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_wp_test_price_at] THEN
  MATCH_MP_TAC BEAL_WP_TEST_PRICE_TRANSFER_TRANS THEN
  ASM_SMT_TAC[BEAL_WP_TEST_PRICE_MEAN_TRANSFER; beal_wp_test_price_at]);;

(* ------------------------------------------------------------------------- *)
(* The pool: the laboratories of a zoom at all scales.                       *)
(* ------------------------------------------------------------------------- *)

(* The cold laboratory at a given scale *)
let beal_wp_pool_frozen = new_definition
 `beal_wp_pool_frozen (k:K ring) (i:K->A) (S:beal_gsys) (Q:beal_gzoom)
                      (v0:K->bool) (g:real) =
    beal_sm_scale k v0 (beal_gauss_zoom_cold_lab k i S Q v0) g`;;

(* It is a scaled model at v0 and kappa = 0 *)
let BEAL_WP_POOL_FROZEN = prove
 (`!(k:K ring) (ka:A ring) i (S:beal_gsys) (Q:beal_gzoom) v0 g.
        beal_gauss_system k ka i S /\ beal_gauss_zoom k S Q /\
        ring_char ka = 0 /\ algebraically_closed_field ka /\
        v0 IN tr_arith_fin_place k /\ &0 < g
        ==> beal_sm_scaled_model k v0 (&0)
              (beal_wp_pool_frozen k i S Q v0 g)`,
  ASM_SMT_TAC[beal_wp_pool_frozen; BEAL_SM_SCALE; BEAL_GAUSS_ZOOM_COLD_LAB]);;

(* The thermal laboratory at a given scale *)
let beal_wp_pool_scaled_warm = new_definition
 `beal_wp_pool_scaled_warm (k:K ring) (i:K->A) (S:beal_gsys) (Q:beal_gzoom)
                           (v:K->bool) (kappa:real) (g:real) (z:ZT) =
    beal_sm_scale k v (beal_gauss_zoom_thermal_lab k i S Q v kappa z) g`;;

(* It is a scaled model at v and kappa *)
let BEAL_WP_POOL_SCALED_WARM = prove
 (`!(k:K ring) (ka:A ring) i (S:beal_gsys) (Q:beal_gzoom) v kappa g z.
        beal_gauss_system k ka i S /\ beal_gauss_zoom k S Q /\
        ring_char ka = 0 /\ algebraically_closed_field ka /\
        v IN tr_arith_fin_place k /\ &0 < kappa /\ &0 < g /\
        z IN beal_gauss_zoom_z Q v kappa
        ==> beal_sm_scaled_model k v kappa
              (beal_wp_pool_scaled_warm k i S Q v kappa g z)`,
  ASM_SMT_TAC[beal_wp_pool_scaled_warm; BEAL_SM_SCALE;
    BEAL_GAUSS_ZOOM_THERMAL_LAB]);;

(* The thermal bill at a given scale *)
let beal_wp_pool_thermal = new_definition
 `beal_wp_pool_thermal (k:K ring) (i:K->A) (S:beal_gsys) (Q:beal_gzoom)
                       (v:K->bool) (kappa:real) (g:real) =
    beal_wp_test_price_mean (beal_gauss_zoom_mean Q v kappa)
      (\z. beal_sm_test_price k v kappa
             (beal_wp_pool_scaled_warm k i S Q v kappa g z))`;;

(* beal_wp_test_price_at for the thermal bill (uses the profile laws). The   *)
(* phantom types are the arena type B of the system and the index type J of  *)
(* the zoom.                                                                 *)
let BEAL_WP_POOL_THERMAL_AT = prove
 (`!(k:K ring) (ka:A ring) i (S:beal_gsys) (Q:beal_gzoom) v kappa g.
        beal_gauss_system k ka i S /\ beal_gauss_zoom k S Q /\
        ring_char ka = 0 /\ algebraically_closed_field ka /\
        v IN tr_arith_fin_place k /\ &0 < kappa /\ &0 < g
        ==> beal_wp_test_price_at (:B) (:J) k
              (beal_wp_pool_thermal k i S Q v kappa g) v kappa`,
  ASM_SMT_TAC[beal_wp_pool_thermal; BEAL_WP_TEST_PRICE_MEAN_AT;
    BEAL_GAUSS_ZOOM_MEAN; BEAL_SM_TEST_PRICE_AT; BEAL_WP_POOL_SCALED_WARM]);;

(* The frame: the tuple (C,W,v0,lab), lab the set of the frozen              *)
(* laboratories at all scales                                                *)
let beal_wp_pool_frame = new_definition
 `beal_wp_pool_frame (k:K ring) (i:K->A) (S:beal_gsys) (Q:beal_gzoom)
                     (v0:K->bool) =
    (beal_wp_test_price_mean beal_wp_factor_mean
       (\g. beal_sm_test_price k v0 (&0) (beal_wp_pool_frozen k i S Q v0 g)),
     (\v kappa.
         if &0 < kappa
         then beal_wp_test_price_mean beal_wp_factor_mean
                (\g. beal_wp_pool_thermal k i S Q v kappa g)
         else beal_sm_test_price k v (&0)
                (beal_gauss_zoom_cold_lab k i S Q v)),
     v0,
     {beal_wp_pool_frozen k i S Q v0 g | g | g IN beal_wp_factor})`;;

(* The components of the frame *)
let BEAL_WP_POOL_FRAME_CLAUSES = prove
 (`!(k:K ring) (i:K->A) (S:beal_gsys) (Q:beal_gzoom) v0.
        beal_wp_frame_c (beal_wp_pool_frame k i S Q v0) =
        beal_wp_test_price_mean beal_wp_factor_mean
          (\g. beal_sm_test_price k v0 (&0)
                 (beal_wp_pool_frozen k i S Q v0 g)) /\
        beal_wp_frame_w (beal_wp_pool_frame k i S Q v0) =
        (\v kappa.
            if &0 < kappa
            then beal_wp_test_price_mean beal_wp_factor_mean
                   (\g. beal_wp_pool_thermal k i S Q v kappa g)
            else beal_sm_test_price k v (&0)
                   (beal_gauss_zoom_cold_lab k i S Q v)) /\
        beal_wp_frame_v0 (beal_wp_pool_frame k i S Q v0) = v0 /\
        beal_wp_frame_lab (beal_wp_pool_frame k i S Q v0) =
        {beal_wp_pool_frozen k i S Q v0 g | g | g IN beal_wp_factor}`,
  REWRITE_TAC[beal_wp_pool_frame; BEAL_WP_FRAME_TUPLE]);;

(* The frame is a frame (the conditions BEAL_WP_FRAME_ICE and                *)
(* BEAL_WP_FRAME_WARM; uses the profile laws)                                *)
let BEAL_WP_POOL_FRAME = prove
 (`!(k:K ring) (ka:A ring) i (S:beal_gsys) (Q:beal_gzoom) v0.
        beal_gauss_system k ka i S /\ beal_gauss_zoom k S Q /\
        ring_char ka = 0 /\ algebraically_closed_field ka /\
        v0 IN tr_arith_fin_place k
        ==> beal_wp_frame k (beal_wp_pool_frame k i S Q v0)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_wp_frame; BEAL_WP_POOL_FRAME_CLAUSES] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[BEAL_GAUSS_SYSTEM_NUMBER_FIELD];
    ASM_REWRITE_TAC[];
    REWRITE_TAC[FORALL_IN_GSPEC; beal_wp_factor; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_WP_POOL_FROZEN];
    MP_TAC(ISPECL
     [`k:K ring`; `beal_wp_factor`; `beal_wp_factor_mean`;
      `\g. beal_sm_test_price (k:K ring) v0 (&0)
             (beal_wp_pool_frozen k (i:K->A) (S:beal_gsys) (Q:beal_gzoom)
                                  v0 g)`;
      `v0:K->bool`; `&0`]
     (INST_TYPE [`:J`,`:I`] BEAL_WP_TEST_PRICE_MEAN_TRANSFER)) THEN
    REWRITE_TAC[BEAL_WP_FACTOR_MEAN] THEN ANTS_TAC THENL
     [REWRITE_TAC[beal_wp_factor; IN_ELIM_THM] THEN
     ASM_SMT_TAC[BEAL_SM_TEST_PRICE_AT; BEAL_WP_POOL_FROZEN];
      MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
      ASM_SMT_TAC[]];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC BEAL_WP_TEST_PRICE_MEAN_AT THEN
    EXISTS_TAC `beal_wp_factor` THEN ASM_SIMP_TAC[BEAL_WP_FACTOR_MEAN;
      beal_wp_factor; IN_ELIM_THM; BEAL_WP_POOL_THERMAL_AT]]);;

(* The product formula gap for a test, before fee *)
let beal_wp_pool_gap = new_definition
 `beal_wp_pool_gap (k:K ring) (i:K->A) (S:beal_gsys) (Q:beal_gzoom)
                   (v0:K->bool) (A:beal_env) (t:beal_wp_test)
                   (s:(K->bool)->bool) (kappa:real) (g:real) =
    sum s (\v. tr_arith_place_weight k (INR v) *
               (beal_sm_test_price k v0 (&0)
                  (beal_wp_pool_frozen k i S Q v0 g) A t -
                beal_wp_pool_thermal k i S Q v kappa g A t)) -
    (beal_sm_test_price k v0 (&0) (beal_wp_pool_frozen k i S Q v0 g) A
       (beal_wp_test_discount kappa t) -
     beal_sm_test_price k v0 (&0) (beal_wp_pool_frozen k i S Q v0 g) A t)`;;

(* The gap is bounded on the factors (uses the profile laws) *)
let BEAL_WP_POOL_GAP_BDD = prove
 (`!(k:K ring) (ka:A ring) i (S:beal_gsys) (Q:beal_gzoom) v0 A t s kappa.
        beal_gauss_system k ka i S /\ beal_gauss_zoom k S Q /\
        ring_char ka = 0 /\ algebraically_closed_field ka /\
        v0 IN tr_arith_fin_place k /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        beal_wp_test k A t /\
        FINITE s /\ s SUBSET tr_arith_fin_place k /\ &0 < kappa
        ==> beal_mean_bdd beal_wp_factor
              (\g. beal_wp_pool_gap k i S Q v0 A t s kappa g)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_wp_pool_gap] THEN
  SUBGOAL_THEN
   `!t'. beal_wp_test (k:K ring) A t'
         ==> beal_mean_bdd beal_wp_factor
               (\g. beal_sm_test_price k v0 (&0)
                      (beal_wp_pool_frozen k (i:K->A) (S:beal_gsys)
                                           (Q:beal_gzoom) v0 g) A t')`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(INST_TYPE [`:J`,`:I`] BEAL_WP_TEST_PRICE_COST_BDD) THEN
    MAP_EVERY EXISTS_TAC [`k:K ring`; `v0:K->bool`; `&0`] THEN
    ASM_REWRITE_TAC[beal_wp_factor; IN_ELIM_THM] THEN
    ASM_SMT_TAC[BEAL_SM_TEST_PRICE_AT; BEAL_WP_POOL_FROZEN];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_MEAN_BDD_SUB THEN CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_MEAN_BDD_SUM THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `v:K->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC BEAL_MEAN_BDD_SMUL THEN
    MATCH_MP_TAC BEAL_MEAN_BDD_SUB THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC(INST_TYPE [`:J`,`:I`] BEAL_WP_TEST_PRICE_COST_BDD) THEN
    MAP_EVERY EXISTS_TAC [`k:K ring`; `v:K->bool`; `kappa:real`] THEN
    ASM_REWRITE_TAC[beal_wp_factor; IN_ELIM_THM] THEN
    ASM_SMT_TAC[BEAL_WP_POOL_THERMAL_AT];
    ASM_SMT_TAC[BEAL_MEAN_BDD_SUB; BEAL_WP_TEST_DISCOUNT]]);;

(* The cold and the warm price of the frame at a test *)
let BEAL_WP_POOL_C_COST = prove
 (`!(k:K ring) (i:K->A) (S:beal_gsys) (Q:beal_gzoom) v0 A t.
        beal_wp_frame_c (beal_wp_pool_frame k i S Q v0) A t =
        beal_wp_factor_mean
          (\g. beal_sm_test_price k v0 (&0)
                 (beal_wp_pool_frozen k i S Q v0 g) A t)`,
  REWRITE_TAC[BEAL_WP_POOL_FRAME_CLAUSES; BEAL_WP_TEST_PRICE_MEAN_COST]);;

let BEAL_WP_POOL_W_COST = prove
 (`!(k:K ring) (i:K->A) (S:beal_gsys) (Q:beal_gzoom) v0 A t v kappa.
        &0 < kappa
        ==> beal_wp_frame_w (beal_wp_pool_frame k i S Q v0) v kappa A t =
            beal_wp_factor_mean
              (\g. beal_wp_pool_thermal k i S Q v kappa g A t)`,
  SIMP_TAC[BEAL_WP_POOL_FRAME_CLAUSES; BEAL_WP_TEST_PRICE_MEAN_COST]);;

(* The criterion on scale-by-scale costs (uses the profile laws) *)
let BEAL_WP_POOL_OK = prove
 (`!(k:K ring) (ka:A ring) i (S:beal_gsys) (Q:beal_gzoom) v0 A t.
        beal_gauss_system k ka i S /\ beal_gauss_zoom k S Q /\
        ring_char ka = 0 /\ algebraically_closed_field ka /\
        v0 IN tr_arith_fin_place k /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        beal_wp_test k A t /\
        (beal_wp_test_taps t
         ==> !g. &0 < g
                 ==> beal_sm_test_price k v0 (&0)
                       (beal_wp_pool_frozen k i S Q v0 g) A t =
                     beal_sm_test_price k v0 (&0)
                       (beal_gauss_zoom_cold_lab k i S Q v0) A t) /\
        (!a g. &0 < a /\ &0 < g
               ==> beal_sm_test_price k v0 (&0)
                     (beal_wp_pool_frozen k i S Q v0 g) A
                     (beal_wp_test_scale a t) =
                   a * beal_sm_test_price k v0 (&0)
                         (beal_wp_pool_frozen k i S Q v0 g) A t) /\
        (beal_wp_test_pure k t
         ==> !v kappa g z.
                v IN tr_arith_fin_place k /\ &0 < kappa /\ &0 < g /\
                z IN beal_gauss_zoom_z Q v kappa
                ==> beal_sm_test_price k v kappa
                      (beal_wp_pool_scaled_warm k i S Q v kappa g z) A t <=
                    beal_sm_test_price k v0 (&0)
                      (beal_wp_pool_frozen k i S Q v0 g) A t) /\
        (!s kappa.
            FINITE s /\ s SUBSET tr_arith_fin_place k /\
            beal_wp_test_covered k s t /\ &0 < kappa
            ==> beal_wp_factor_mean
                  (\g. beal_wp_pool_gap k i S Q v0 A t s kappa g) <=
                kappa * beal_wp_test_fee k A t)
        ==> beal_wp_frame_ok k (beal_wp_pool_frame k i S Q v0) A t`,
  REPEAT GEN_TAC THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(LABEL_TAC "pf") THEN
  ASSUME_TAC BEAL_WP_FACTOR_MEAN THEN
  REWRITE_TAC[beal_wp_frame_ok; BEAL_WP_POOL_C_COST] THEN
  REWRITE_TAC(map (fun n ->
     el n (CONJUNCTS(SPEC_ALL BEAL_WP_POOL_FRAME_CLAUSES))) [2;3]) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[IMP_CONJ; FORALL_IN_GSPEC] THEN
    REWRITE_TAC[beal_wp_factor; IN_ELIM_THM] THEN
    X_GEN_TAC `g0:real` THEN DISCH_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    GEN_REWRITE_TAC LAND_CONV
     [GSYM(MATCH_MP BEAL_MEAN_CONST BEAL_WP_FACTOR_MEAN)] THEN
    MATCH_MP_TAC BEAL_MEAN_LOCAL THEN EXISTS_TAC `beal_wp_factor` THEN
    ASM_SIMP_TAC[beal_wp_factor; IN_ELIM_THM];
    X_GEN_TAC `a:real` THEN DISCH_TAC THEN
    GEN_REWRITE_TAC RAND_CONV
     [GSYM(MATCH_MP BEAL_MEAN_MUL BEAL_WP_FACTOR_MEAN)] THEN
    MATCH_MP_TAC BEAL_MEAN_LOCAL THEN EXISTS_TAC `beal_wp_factor` THEN
    ASM_SIMP_TAC[beal_wp_factor; IN_ELIM_THM];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_WP_POOL_W_COST] THEN
    MATCH_MP_TAC BEAL_MEAN_MONO THEN EXISTS_TAC `beal_wp_factor` THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC(INST_TYPE [`:J`,`:I`] BEAL_WP_TEST_PRICE_COST_BDD) THEN
      MAP_EVERY EXISTS_TAC [`k:K ring`; `v:K->bool`; `kappa:real`] THEN
      ASM_SIMP_TAC[beal_wp_factor; IN_ELIM_THM; BEAL_WP_POOL_THERMAL_AT];
      MATCH_MP_TAC(INST_TYPE [`:J`,`:I`] BEAL_WP_TEST_PRICE_COST_BDD) THEN
      MAP_EVERY EXISTS_TAC [`k:K ring`; `v0:K->bool`; `&0`] THEN
      ASM_REWRITE_TAC[beal_wp_factor; IN_ELIM_THM] THEN
      ASM_SMT_TAC[BEAL_SM_TEST_PRICE_AT; BEAL_WP_POOL_FROZEN];
      ALL_TAC] THEN
    X_GEN_TAC `g:real` THEN REWRITE_TAC[beal_wp_factor; IN_ELIM_THM] THEN
    DISCH_TAC THEN
    REWRITE_TAC[beal_wp_pool_thermal; BEAL_WP_TEST_PRICE_MEAN_COST] THEN
    MATCH_MP_TAC BEAL_MEAN_LE_CONST THEN
    EXISTS_TAC `beal_gauss_zoom_z (Q:beal_gzoom) v kappa` THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[BEAL_GAUSS_ZOOM_MEAN];
      MATCH_MP_TAC(INST_TYPE [`:J`,`:I`] BEAL_WP_TEST_PRICE_COST_BDD) THEN
      MAP_EVERY EXISTS_TAC [`k:K ring`; `v:K->bool`; `kappa:real`] THEN
      ASM_SMT_TAC[BEAL_SM_TEST_PRICE_AT; BEAL_WP_POOL_SCALED_WARM];
      ASM_SMT_TAC[]];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_WP_POOL_W_COST] THEN
    REMOVE_THEN "pf" (MP_TAC o SPECL [`s:(K->bool)->bool`; `kappa:real`]) THEN
    ASM_SIMP_TAC[beal_wp_pool_gap; BEAL_MEAN_SUB; BEAL_MEAN_SUM;
                 BEAL_MEAN_MUL] THEN
    ASM_SMT_TAC[]]);;

type_invention_error := false;;
