(* ========================================================================= *)
(* The window protocol of a zoom of a valid Gauss system: every protocol of  *)
(* multiplexed sensors has the page properties                               *)
(* (Beal/beal_window_protocol_page.ml) in the laboratories of the zoom. The  *)
(* sensor formula gives the bid of the rig of a protocol against its         *)
(* baseline in every scaled model that carries a generic arena; differences  *)
(* of bids (live against idle, frozen against warm, with and without the     *)
(* discount) then track differences of protocol prices, and the              *)
(* transmission inequality (Beal/beal_window_protocol_transmit.ml) becomes   *)
(* the product formula of the page.                                          *)
(*                                                                           *)
(*   beal_gauss_zoom_bench k e S Q A J D N P v tt : J->real                  *)
(*                         the baseline in a particular cold laboratory (J   *)
(*                         the index type of the zoom)                       *)
(*   The theorems, in the order of the file: BEAL_GAUSS_ZOOM_NEAR_BID, _NET, *)
(*   _COVARY, _ICE_NET, _HOMOGENEOUS, _ICE, _ICE_0, _BENCH_WARM, _MELT,      *)
(*   _DOMINANCE, _PAGE (every protocol has the page properties) and          *)
(*   BEAL_GAUSS_ZOOM_SHEET (the window protocol of a zoom of a valid Gauss   *)
(*   system).                                                                *)
(*                                                                           *)
(* Encoding (that of Beal/beal_window_protocol_quote.ml,                     *)
(* Beal/beal_window_protocol_transmit.ml for the quotes and of               *)
(* Beal/beal_window_protocol_page.ml for the page).                          *)
(* - The number field is k:K ring (number_field k); the algebraically        *)
(*   closed field of characteristic 0 is ka:A ring with                      *)
(*   algebraically_closed_field ka /\ ring_char ka = 0; the embedding is     *)
(*   e:K->A with ring_homomorphism (k,ka) e. The protocol is P:beal_wp_mux   *)
(*   with beal_wp_mux k A J D N P, FINITE and nonempty                       *)
(*   beal_cone_env_carrier A, FINITE J, FINITE D (the typing of the files of *)
(*   the quotes, in their order).                                            *)
(* - A scaled model is Z:beal_sm with beal_sm_scaled_model k v kappa Z (it   *)
(*   contains number_field k and v IN tr_arith_fin_place k); an arena of it  *)
(*   is a:beal_arena with beal_gauss_arena ka (beal_sm_ring Z) a; that the   *)
(*   embedding of the arena after e is the embedding of Z is the equation of *)
(*   the two maps on the carrier of k (as in beal_wp_mux_formula); that the  *)
(*   arena is generic for the laboratory y is                                *)
(*   beal_gauss_arena_generic a (beal_lm_pm (beal_sm_lab Z y)); a sequence   *)
(*   on the index type of Z is b:I->real.                                    *)
(* - The Gauss system and its zoom are S:beal_gsys, Q:beal_gzoom with        *)
(*   beal_gauss_system k ka e S (it contains number_field k and the          *)
(*   homomorphism e), beal_gauss_zoom k S Q; that the system is valid is     *)
(*   beal_gauss_system_valid k ka e S. The cold and the thermal laboratories *)
(*   are beal_gauss_zoom_cold_lab k e S Q v (a scaled model at (v, 0)) and   *)
(*   beal_gauss_zoom_thermal_lab k e S Q v kappa z (at (v, kappa), for       *)
(*   &0 < kappa and z IN beal_gauss_zoom_z Q v kappa); the scales of the     *)
(*   zoom are \i. &(beal_gauss_zoom_b Q i); the arena of the system is       *)
(*   beal_gauss_system_arena S.                                              *)
(* - Asymptotic quantities: beal_wp_mux_bid, beal_wp_mux_baseline,           *)
(*   beal_wp_mux_frozen, beal_wp_mux_warm, beal_gauss_zoom_bench are         *)
(*   representatives (sequences on the index type of the scaled model, of    *)
(*   the zoom); differences are pointwise (\y. x y - x' y); the relations    *)
(*   are beal_asym_near, beal_asym_tracks of                                 *)
(*   Beal/beal_window_protocol_near.ml along beal_sm_u Z resp.               *)
(*   beal_gauss_zoom_u Q; a function of the parameter tt is \tt y. ..;       *)
(*   eventually for large tt is eventually .. at_posinfinity. The            *)
(*   constants: h = 1 is &1, beta = 0 is \s (n:num). &0 (the term of         *)
(*   Beal/beal_window_protocol_transmit.ml), live and idle are T and F; the  *)
(*   multiple of de by g is \j. g * de j (the form of                        *)
(*   BEAL_GAUSS_ZOOM_PAGE_HOM).                                              *)
(* - The price of a protocol in a scaled model is                            *)
(*   beal_wp_mux_cost k v kappa A J D N P Z de, a REAL number                *)
(*   (Beal/beal_sensor_read.ml); the equations and inequalities between      *)
(*   protocol prices (BEAL_GAUSS_ZOOM_COVARY, _HOMOGENEOUS, _DOMINANCE) are  *)
(*   equations and inequalities of reals.                                    *)
(* - BEAL_GAUSS_ZOOM_BENCH_WARM: both sides are the same function of the     *)
(*   measures of the laboratories, and Bose universality gives the equality  *)
(*   of the measures (beal_meas_eq); so the statement is the EQUATION of the *)
(*   two sequences (stronger than beal_asym_eq), and the proof of            *)
(*   BEAL_GAUSS_ZOOM_MELT rewrites with it. It has no hypothesis on A, J, D, *)
(*   N, P.                                                                   *)
(* - BEAL_GAUSS_ZOOM_PAGE: the conclusion is                                 *)
(*   beal_gauss_zoom_page (:I) k e S Q A J D N P of                          *)
(*   Beal/beal_window_protocol_page.ml, polymorphic in the phantom type I of *)
(*   its condition of boundedness; BEAL_GAUSS_ZOOM_SHEET:                    *)
(*   beal_gauss_zoom_window_protocol (:I) k e S Q.                           *)
(* - The typing hypotheses are explicit, as in the files below. Hypotheses   *)
(*   that a present typing hypothesis contains are not repeated              *)
(*   (number_field k and v IN tr_arith_fin_place k next to a scaled model;   *)
(*   number_field k and ring_homomorphism (k,ka) e next to a Gauss system).  *)
(* - BEAL_GAUSS_ZOOM_NEAR_BID: the quantifiers after eventually are prenex,  *)
(*   with the typing of the arena among the hypotheses.                      *)
(* - BEAL_GAUSS_ZOOM_COVARY: the arena a and the map e occur in the          *)
(*   hypotheses only; the statement says that the equation holds as soon as  *)
(*   SOME arena is generic for all laboratories of Z.                        *)
(* - BEAL_GAUSS_ZOOM_DOMINANCE: that every denominator is 1 is asked on D,   *)
(*   with ring_1 k (the form of BEAL_GAUSS_ZOOM_PAGE_DOM).                   *)
(* THE LAWS.                                                                 *)
(* - The sensor formula: the statements have the typing only, and the law    *)
(*   BEAL_WP_SENSOR_FORMULA of Beal/beal_sensor_main.ml is cited (see the    *)
(*   head of Beal/beal_sensor_formula.ml). It enters directly in             *)
(*   BEAL_GAUSS_ZOOM_NEAR_BID (its first part: beal_wp_mux_formula (:A) (:B) *)
(*   (:I) at the type A of ka and the types B, I of the scaled models) and   *)
(*   in BEAL_GAUSS_ZOOM_PAGE (its second part: beal_wp_mux_bounded at (:B)   *)
(*   (:I) for the condition of boundedness and at (:B) (:J), J               *)
(*   the index type of the zoom, for the condition BEAL_GAUSS_ZOOM_PAGE_PF); *)
(*   the other statements that use it do so through these two.               *)
(* - The cost laws (BEAL_GAUSS_ZOOM_COVARY through BEAL_WP_MUX_BID_SCALE,    *)
(*   BEAL_GAUSS_ZOOM_PAGE through BEAL_WP_MUX_TRANSMIT), the penalty bound   *)
(*   (BEAL_GAUSS_ZOOM_PAGE through BEAL_WP_MUX_TRANSMIT), the universal Bose *)
(*   laws (BEAL_GAUSS_ZOOM_BENCH_WARM: the law BEAL_UNIV_BOSE_MU_EQ): the    *)
(*   statements have no hypothesis for them, and Beal/beal_cone.ml,          *)
(*   Beal/beal_degree_penalty.ml, Beal/beal_bose_existence.ml are needs      *)
(*   lines.                                                                  *)
(* Support lemmas (they stand before the theorems):                          *)
(* BEAL_GAUSS_ZOOM_ASYM_SUB_SMUL, _ASYM_LE_SUB (differences                  *)
(* of asymptotic quantities respect beal_asym_eq and beal_asym_le);          *)
(* BEAL_GAUSS_ZOOM_COLD_LAB_ARENA, BEAL_GAUSS_ZOOM_THERMAL_LAB_ARENA (the    *)
(* arena of the system is an arena of the laboratory, compatible with its    *)
(* embedding and generic for its prices; the net and the seed scales of the  *)
(* laboratory are those of the zoom); BEAL_SM_SCALE_ARENA (the same for the  *)
(* rescaled arena in a rescaled model).                                      *)
(* Inputs: Beal/beal_window_protocol_page.ml (the page),                     *)
(* Beal/beal_bose_gauss.ml, Beal/beal_sensor_formula.ml                      *)
(* (beal_wp_mux_formula, beal_wp_mux_bounded, beal_wp_mux_correction),       *)
(* Beal/beal_cone_costs.ml with Beal/beal_cone_costs_b.ml,                   *)
(* Beal/beal_degree_degree_bound.ml, Beal/beal_window_protocol_transmit.ml   *)
(* (BEAL_WP_MUX_TRANSMIT; through it Beal/beal_window_protocol_quote.ml:     *)
(* beal_wp_mux_bid, beal_wp_mux_frozen, beal_wp_mux_warm with                *)
(* BEAL_WP_MUX_BID_SCALE, _FROZEN_EQ, _WARM_EQ, _WARM_LE, _FROZEN_SCALE;     *)
(* Beal/beal_window_protocol_near.ml; Beal/beal_window_protocol_balance.ml:  *)
(* beal_wp_mux_dues, beal_wp_mux_offset, beal_wp_mux_beta; and               *)
(* BEAL_PP_RIG_BID_EQ, BEAL_PP_AV_VARS), and the four files of the laws      *)
(* named above. Uses the sensor formula, the cost laws, the penalty bound    *)
(* and the universal Bose laws.                                              *)
(* Arithmetic priority: real. Index binders are annotated (n:num, N:num); no *)
(* set abstraction.                                                          *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_window_protocol_page.ml";;
needs "Beal/beal_bose_gauss.ml";;
needs "Beal/beal_sensor_formula.ml";;
needs "Beal/beal_cone_costs.ml";;
needs "Beal/beal_cone_costs_b.ml";;
needs "Beal/beal_degree_degree_bound.ml";;
needs "Beal/beal_window_protocol_transmit.ml";;
needs "Beal/beal_cone.ml";;                  (* the cost laws                *)
needs "Beal/beal_degree_penalty.ml";;        (* the penalty bound            *)
needs "Beal/beal_bose_existence.ml";;        (* the universal Bose laws      *)
needs "Beal/beal_sensor_main.ml";;           (* the sensor formula           *)
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Support: differences of asymptotic quantities respect the equality and    *)
(* the order. They are applied by MATCH_MP_TAC, which matches up to the      *)
(* names of bound variables (BEAL_ASYM_LINARITH_TAC distinguishes atoms      *)
(* that differ in them).                                                     *)
(* ------------------------------------------------------------------------- *)

let BEAL_GAUSS_ZOOM_ASYM_SUB_SMUL = prove
 (`!(u:(I)net) x x' y y' g.
        beal_asym_eq u x (\i. g * x' i) /\ beal_asym_eq u y (\i. g * y' i)
        ==> beal_asym_eq u (\i. x i - y i) (\i. g * (x' i - y' i))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[REAL_SUB_LDISTRIB] THEN
  DISCH_THEN(fun th -> BEAL_ASYM_LINARITH_TAC[th]));;

let BEAL_GAUSS_ZOOM_ASYM_LE_SUB = prove
 (`!(u:(I)net) x y c.
        beal_asym_le u x y
        ==> beal_asym_le u (\i. x i - c i) (\i. y i - c i)`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> BEAL_ASYM_LINARITH_TAC[th]));;

(* ------------------------------------------------------------------------- *)
(* Support: the arena of a Gauss system in the cold and the thermal          *)
(* laboratories of a zoom (for BEAL_GAUSS_ZOOM_ICE_NET, _ICE, _BENCH_WARM,   *)
(* _MELT, _PAGE), and the rescaled arena in a rescaled model (for            *)
(* BEAL_GAUSS_ZOOM_COVARY).                                                  *)
(* ------------------------------------------------------------------------- *)

let BEAL_GAUSS_ZOOM_COLD_LAB_ARENA = prove
 (`!(k:K ring) (ka:A ring) e (S:beal_gsys) (Q:beal_gzoom) v.
        beal_gauss_system k ka e S /\ beal_gauss_zoom k S Q /\
        v IN tr_arith_fin_place k
        ==> beal_gauss_arena ka
              (beal_sm_ring (beal_gauss_zoom_cold_lab k e S Q v))
              (beal_gauss_system_arena S) /\
            (!x. beal_gauss_arena_emb (beal_gauss_system_arena S) (e x) =
                 beal_sm_emb (beal_gauss_zoom_cold_lab k e S Q v) x) /\
            (!y. beal_gauss_arena_generic (beal_gauss_system_arena S)
                   (beal_lm_pm
                      (beal_sm_lab (beal_gauss_zoom_cold_lab k e S Q v) y))) /\
            beal_sm_u (beal_gauss_zoom_cold_lab k e S Q v) =
            beal_gauss_zoom_u Q /\
            (!y. beal_sm_b (beal_gauss_zoom_cold_lab k e S Q v) y =
                 &(beal_gauss_zoom_b Q y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_sm_ring (beal_gauss_zoom_cold_lab (k:K ring) (e:K->A) (S:beal_gsys)
                                           (Q:beal_gzoom) v) =
    beal_gauss_system_ring S`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[beal_gauss_zoom_cold_lab; BEAL_SM_OF_PRICES_RING;
     BEAL_GAUSS_SYSTEM_LAB; BEAL_GAUSS_ZOOM_COLD];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_GAUSS_ZOOM_COLD_LAB_PRICE; beal_gauss_zoom_cold_lab;
    BEAL_SM_OF_PRICES_CLAUSES; BEAL_GAUSS_SYSTEM_ARENA;
    BEAL_GAUSS_SYSTEM_GENERIC_LAB; BEAL_GAUSS_ZOOM_COLD]);;

let BEAL_GAUSS_ZOOM_THERMAL_LAB_ARENA = prove
 (`!(k:K ring) (ka:A ring) e (S:beal_gsys) (Q:beal_gzoom) v kappa (z:ZT).
        beal_gauss_system k ka e S /\ beal_gauss_zoom k S Q /\
        v IN tr_arith_fin_place k /\ z IN beal_gauss_zoom_z Q v kappa
        ==> beal_gauss_arena ka
              (beal_sm_ring (beal_gauss_zoom_thermal_lab k e S Q v kappa z))
              (beal_gauss_system_arena S) /\
            (!x. beal_gauss_arena_emb (beal_gauss_system_arena S) (e x) =
                 beal_sm_emb
                   (beal_gauss_zoom_thermal_lab k e S Q v kappa z) x) /\
            (!y. beal_gauss_arena_generic (beal_gauss_system_arena S)
                   (beal_lm_pm
                      (beal_sm_lab
                         (beal_gauss_zoom_thermal_lab k e S Q v kappa z)
                         y))) /\
            beal_sm_u (beal_gauss_zoom_thermal_lab k e S Q v kappa z) =
            beal_gauss_zoom_u Q /\
            (!y. beal_sm_b (beal_gauss_zoom_thermal_lab k e S Q v kappa z) y =
                 &(beal_gauss_zoom_b Q y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_sm_ring (beal_gauss_zoom_thermal_lab (k:K ring) (e:K->A)
                    (S:beal_gsys) (Q:beal_gzoom) v kappa (z:ZT)) =
    beal_gauss_system_ring S`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[beal_gauss_zoom_thermal_lab; BEAL_SM_OF_PRICES_RING;
     BEAL_GAUSS_SYSTEM_LAB; BEAL_GAUSS_ZOOM_PR];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_GAUSS_ZOOM_THERMAL_LAB_PRICE; beal_gauss_zoom_thermal_lab;
    BEAL_SM_OF_PRICES_CLAUSES; BEAL_GAUSS_SYSTEM_ARENA;
    BEAL_GAUSS_SYSTEM_GENERIC_LAB; BEAL_GAUSS_ZOOM_PR]);;

let BEAL_SM_SCALE_ARENA = prove
 (`!(k:K ring) (ka:A ring) e v kappa (Z:beal_sm) (a:beal_arena) g.
        beal_sm_scaled_model k v kappa Z /\
        beal_gauss_arena ka (beal_sm_ring Z) a /\
        (!x. x IN ring_carrier k
             ==> beal_gauss_arena_emb a (e x) = beal_sm_emb Z x) /\
        (!y. beal_gauss_arena_generic a (beal_lm_pm (beal_sm_lab Z y))) /\
        &0 < g
        ==> beal_gauss_arena ka (beal_sm_ring (beal_sm_scale k v Z g))
                             (beal_gauss_arena_scale a g) /\
            (!x. x IN ring_carrier k
                 ==> beal_gauss_arena_emb (beal_gauss_arena_scale a g) (e x) =
                     beal_sm_emb (beal_sm_scale k v Z g) x) /\
            (!y. beal_gauss_arena_generic (beal_gauss_arena_scale a g)
                   (beal_lm_pm (beal_sm_lab (beal_sm_scale k v Z g) y))) /\
            beal_sm_u (beal_sm_scale k v Z g) = beal_sm_u Z /\
            (!y. beal_sm_b (beal_sm_scale k v Z g) y = g * beal_sm_b Z y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_sm_ring (beal_sm_scale (k:K ring) v (Z:beal_sm) g) = beal_sm_ring Z`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[beal_sm_scale; BEAL_SM_OF_PRICES_RING; BEAL_CONE_PM_SCALE_RING;
     BEAL_SM_LAB_RING];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_SM_SCALE_PRICE; BEAL_GAUSS_ARENA_SCALE_EMB; beal_sm_scale;
    BEAL_SM_OF_PRICES_CLAUSES; BEAL_GAUSS_ARENA_SCALE;
    BEAL_GAUSS_ARENA_GENERIC_SCALE]);;

(* ------------------------------------------------------------------------- *)
(* The bid of a protocol against its baseline: the sensor formula in the     *)
(* form used along a zoom (the law is BEAL_WP_SENSOR_FORMULA).               *)
(* ------------------------------------------------------------------------- *)

(* From the sensor formula (BEAL_WP_SENSOR_FORMULA, its first part by        *)
(* BEAL_WP_MUX_FORMULA_APPLY): the variables of the sensors are              *)
(* beal_pp_vars of the arena (BEAL_PP_AV_VARS), the raw cost is then the     *)
(* bid (BEAL_PP_RIG_BID_EQ).                                                 *)
let BEAL_GAUSS_ZOOM_NEAR_BID = prove
 (`!(k:K ring) (ka:A ring) A J D (N:num) P e v kappa h de be eps.
        beal_wp_mux k A J D N P /\
        FINITE (beal_cone_env_carrier A) /\ ~(beal_cone_env_carrier A = {}) /\
        FINITE J /\ FINITE D /\
        number_field k /\
        algebraically_closed_field ka /\ ring_char ka = 0 /\
        ring_homomorphism (k,ka) e /\
        v IN tr_arith_fin_place k /\ &0 < h /\ &0 < eps
        ==> eventually
             (\tt. !live (Z:beal_sm) (b:I->real) (a:beal_arena).
                     beal_sm_scaled_model k v kappa Z /\
                     (?g. &0 < g /\ !y. beal_sm_b Z y = g * b y) /\
                     beal_gauss_arena ka (beal_sm_ring Z) a /\
                     (!x. x IN ring_carrier k
                          ==> beal_gauss_arena_emb a (e x) =
                              beal_sm_emb Z x) /\
                     (!y. beal_gauss_arena_generic a
                            (beal_lm_pm (beal_sm_lab Z y)))
                     ==> beal_asym_near (beal_sm_u Z)
                           (\y. beal_wp_mux_bid k ka A J D N P h de be live e
                                  Z a b tt y -
                                beal_wp_mux_baseline A J D N P h tt Z b y)
                           ((if live
                             then beal_wp_mux_cost k v kappa A J D N P Z de
                             else &0) -
                            beal_wp_mux_correction k D N P v kappa be)
                           eps)
             at_posinfinity`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_WP_SENSOR_FORMULA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`v:K->bool`; `kappa:real`; `h:real`; `de:idx->real`;
    `be:idx->num->real`; `eps:real`] o
   MATCH_MP BEAL_WP_MUX_FORMULA_APPLY o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `tt:real` THEN REWRITE_TAC[] THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [beal_gauss_arena]) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`live:bool`; `Z:beal_sm`; `b:I->real`; `ka:A ring`; `e:K->A`;
    `beal_gauss_arena_emb (a:beal_arena)`;
    `\(y:I). beal_pp_vars (beal_wp_mux_assign A J D N (P:beal_wp_mux) (b y)) D
               (beal_wp_mux_term N P) (a:beal_arena)
               (beal_pp_wt (beal_wp_mux_score P h tt de be)
                           (beal_sm_b (Z:beal_sm) y))`]) THEN
  ASM_SIMP_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[beal_pp_vars; beal_pp_sig; beal_gauss_arena_x;
      BEAL_PP_AV_VARS; beal_pp_wt];
    ALL_TAC] THEN
  REWRITE_TAC[beal_asym_near] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:I` THEN
  AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN
  AP_TERM_TAC THEN
  REWRITE_TAC[beal_wp_mux_raw; beal_wp_mux_bid] THEN
  ASM_SMT_TAC[BEAL_PP_RIG_BID_EQ; BEAL_WP_MUX_TERM_FINITE;
    BEAL_WP_MUX_ASSIGN_FINITE; BEAL_WP_MUX_ASSIGN_NONEMPTY; BEAL_WP_MUX_RIG;
      BEAL_SM_LAB; BEAL_LM_PM; BEAL_SM_LAB_RING]);;

(* From BEAL_GAUSS_ZOOM_NEAR_BID: BEAL_ASYM_NEAR_DIFF of the live and the    *)
(* idle bid.                                                                 *)
let BEAL_GAUSS_ZOOM_NET = prove
 (`!(k:K ring) (ka:A ring) A J D (N:num) P e v kappa (Z:beal_sm)
    (a:beal_arena) (b:I->real) h de.
        beal_wp_mux k A J D N P /\
        FINITE (beal_cone_env_carrier A) /\ ~(beal_cone_env_carrier A = {}) /\
        FINITE J /\ FINITE D /\
        algebraically_closed_field ka /\ ring_char ka = 0 /\
        ring_homomorphism (k,ka) e /\
        beal_sm_scaled_model k v kappa Z /\
        beal_gauss_arena ka (beal_sm_ring Z) a /\
        (!x. x IN ring_carrier k
             ==> beal_gauss_arena_emb a (e x) = beal_sm_emb Z x) /\
        (!y. beal_gauss_arena_generic a (beal_lm_pm (beal_sm_lab Z y))) /\
        (?g. &0 < g /\ !y. beal_sm_b Z y = g * b y) /\
        &0 < h
        ==> beal_asym_tracks (beal_sm_u Z)
              (\tt y. beal_wp_mux_bid k ka A J D N P h de (\s (n:num). &0) T e
                        Z a b tt y -
                      beal_wp_mux_bid k ka A J D N P h de (\s (n:num). &0) F e
                        Z a b tt y)
              (beal_wp_mux_cost k v kappa A J D N P Z de)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[beal_asym_tracks] THEN X_GEN_TAC `eps:real` THEN DISCH_TAC THEN
  MP_TAC(INST [`(\s (n:num). &0):idx->num->real`,`be:idx->num->real`;
               `eps / &2`,`eps:real`] (SPEC_ALL BEAL_GAUSS_ZOOM_NEAR_BID)) THEN
  ASM_REWRITE_TAC[REAL_HALF] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_SM_NUMBER_FIELD; BEAL_SM_FIN_PLACE]; ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `tt:real` THEN REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(SPECL [`T`; `Z:beal_sm`; `b:I->real`; `a:beal_arena`] th) THEN
    MP_TAC(SPECL [`F`; `Z:beal_sm`; `b:I->real`; `a:beal_arena`] th)) THEN
  ASM_REWRITE_TAC[IMP_IMP] THEN ONCE_REWRITE_TAC[CONJ_SYM] THEN
  DISCH_THEN(MP_TAC o MATCH_MP BEAL_ASYM_NEAR_DIFF) THEN
  REWRITE_TAC[REAL_ARITH `(c - x) - (&0 - x):real = c`]);;

(* From BEAL_GAUSS_ZOOM_NET in the rescaled model and for the rescaled       *)
(* protocol, BEAL_WP_MUX_BID_SCALE and BEAL_ASYM_TRACKS_EQ.                  *)
let BEAL_GAUSS_ZOOM_COVARY = prove
 (`!(k:K ring) (ka:A ring) A J D (N:num) P e v kappa (Z:beal_sm)
    (a:beal_arena) de g.
        beal_wp_mux k A J D N P /\
        FINITE (beal_cone_env_carrier A) /\ ~(beal_cone_env_carrier A = {}) /\
        FINITE J /\ FINITE D /\
        algebraically_closed_field ka /\ ring_char ka = 0 /\
        ring_homomorphism (k,ka) e /\
        beal_sm_scaled_model k v kappa Z /\
        beal_gauss_arena ka (beal_sm_ring Z) a /\
        (!x. x IN ring_carrier k
             ==> beal_gauss_arena_emb a (e x) = beal_sm_emb Z x) /\
        (!y:I. beal_gauss_arena_generic a (beal_lm_pm (beal_sm_lab Z y))) /\
        &0 < g
        ==> beal_wp_mux_cost k v kappa A J D N P (beal_sm_scale k v Z g) de =
            inv g *
            beal_wp_mux_cost k v kappa A J D N (beal_wp_mux_scale P g (inv g))
              Z de`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_SM_SCALE_ARENA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < inv g /\ &0 < g * &1` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_INV_EQ; REAL_MUL_RID]; ALL_TAC] THEN
  MP_TAC(INST
   [`beal_wp_mux_scale (P:beal_wp_mux) g (inv g)`,`P:beal_wp_mux`;
    `beal_sm_b (Z:beal_sm)`,`b:I->real`; `g * &1`,`h:real`]
   (SPEC_ALL BEAL_GAUSS_ZOOM_NET)) THEN
  ASM_SIMP_TAC[BEAL_WP_MUX_SCALE] THEN ANTS_TAC THENL
   [EXISTS_TAC `&1` THEN REWRITE_TAC[REAL_LT_01; REAL_MUL_LID]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `inv g` o
    MATCH_MP (REWRITE_RULE[IMP_CONJ] BEAL_ASYM_TRACKS_SMUL)) THEN
  MP_TAC(INST
   [`beal_sm_scale (k:K ring) v (Z:beal_sm) g`,`Z:beal_sm`;
    `beal_gauss_arena_scale (a:beal_arena) g`,`a:beal_arena`;
    `beal_sm_b (Z:beal_sm)`,`b:I->real`; `&1`,`h:real`]
   (SPEC_ALL BEAL_GAUSS_ZOOM_NET)) THEN
  ASM_SIMP_TAC[REAL_LT_01; BEAL_SM_SCALE] THEN ANTS_TAC THENL
   [EXISTS_TAC `g:real` THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP (ONCE_REWRITE_RULE
   [TAUT `a /\ b /\ c /\ d ==> e <=> b /\ c ==> a /\ d ==> e`]
   BEAL_ASYM_TRACKS_EQ)) THEN
  ASM_SIMP_TAC[BEAL_SM_U; BEAL_GAUSS_ZOOM_ASYM_SUB_SMUL; ETA_AX;
    BEAL_WP_MUX_BID_SCALE]);;

(* ------------------------------------------------------------------------- *)
(* Along a zoom of a valid Gauss system.                                     *)
(* ------------------------------------------------------------------------- *)

(* From BEAL_GAUSS_ZOOM_NET in the cold laboratory and                       *)
(* BEAL_WP_MUX_FROZEN_EQ.                                                    *)
let BEAL_GAUSS_ZOOM_ICE_NET = prove
 (`!(k:K ring) (ka:A ring) A J D (N:num) P e (S:beal_gsys) (Q:beal_gzoom)
    v h de.
        beal_wp_mux k A J D N P /\
        FINITE (beal_cone_env_carrier A) /\ ~(beal_cone_env_carrier A = {}) /\
        FINITE J /\ FINITE D /\
        algebraically_closed_field ka /\ ring_char ka = 0 /\
        beal_gauss_system k ka e S /\ beal_gauss_zoom k S Q /\
        beal_gauss_system_valid k ka e S /\ v IN tr_arith_fin_place k /\
        &0 < h
        ==> beal_asym_tracks (beal_gauss_zoom_u Q)
              (\tt y. beal_wp_mux_frozen k ka A J D N P h de (\s (n:num). &0)
                        T e S Q tt y -
                      beal_wp_mux_frozen k ka A J D N P h de (\s (n:num). &0)
                        F e S Q tt y)
              (beal_wp_mux_cost k v (&0) A J D N P
                 (beal_gauss_zoom_cold_lab k e S Q v) de)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_GAUSS_SYSTEM_BASE) THEN
  MP_TAC(INST [`e:K->A`,`i:K->A`] (SPEC_ALL BEAL_GAUSS_ZOOM_COLD_LAB)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:K ring`; `ka:A ring`; `A:beal_env`; `J:idx->bool`; `D:idx->bool`;
    `N:num`; `P:beal_wp_mux`; `e:K->A`; `v:K->bool`; `&0`;
    `beal_gauss_zoom_cold_lab (k:K ring) (e:K->A) (S:beal_gsys)
                              (Q:beal_gzoom) v`;
    `beal_gauss_system_arena (S:beal_gsys)`;
    `\i:J. &(beal_gauss_zoom_b (Q:beal_gzoom) i)`; `h:real`; `de:idx->real`]
   BEAL_GAUSS_ZOOM_NET) THEN
  ASM_SIMP_TAC[BEAL_GAUSS_ZOOM_COLD_LAB_ARENA] THEN ANTS_TAC THENL
   [EXISTS_TAC `&1` THEN REWRITE_TAC[REAL_LT_01; REAL_MUL_LID]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(q <=> p) ==> p ==> q`) THEN
  MATCH_MP_TAC BEAL_ASYM_TRACKS_CONG THEN
  ASM_SIMP_TAC[BEAL_DEG_EXPOSED_ASYM_SUB; ETA_AX; BEAL_WP_MUX_FROZEN_EQ]);;

(* From BEAL_GAUSS_ZOOM_ICE_NET for P and for the protocol scaled by g,      *)
(* BEAL_WP_MUX_FROZEN_SCALE and BEAL_ASYM_TRACKS_EQ.                         *)
let BEAL_GAUSS_ZOOM_HOMOGENEOUS = prove
 (`!(k:K ring) (ka:A ring) A J D (N:num) P e (S:beal_gsys) (Q:beal_gzoom)
    v de g.
        beal_wp_mux k A J D N P /\
        FINITE (beal_cone_env_carrier A) /\ ~(beal_cone_env_carrier A = {}) /\
        FINITE J /\ FINITE D /\
        algebraically_closed_field ka /\ ring_char ka = 0 /\
        beal_gauss_system k ka e S /\ beal_gauss_zoom k S Q /\
        beal_gauss_system_valid k ka e S /\ v IN tr_arith_fin_place k /\
        &0 < g
        ==> beal_wp_mux_cost k v (&0) A J D N (beal_wp_mux_scale P g (&1))
              (beal_gauss_zoom_cold_lab k e S Q v) (\j. g * de j) =
            g * beal_wp_mux_cost k v (&0) A J D N P
                  (beal_gauss_zoom_cold_lab k e S Q v) de`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(INST [`&1`,`h:real`] (SPEC_ALL BEAL_GAUSS_ZOOM_ICE_NET)) THEN
  ASM_REWRITE_TAC[REAL_LT_01] THEN
  DISCH_THEN(MP_TAC o SPEC `g:real` o
    MATCH_MP (REWRITE_RULE[IMP_CONJ] BEAL_ASYM_TRACKS_SMUL)) THEN
  MP_TAC(INST
   [`beal_wp_mux_scale (P:beal_wp_mux) g (&1)`,`P:beal_wp_mux`;
    `g * &1`,`h:real`; `\j:idx. g * de j`,`de:idx->real`]
   (SPEC_ALL BEAL_GAUSS_ZOOM_ICE_NET)) THEN
  ASM_SIMP_TAC[BEAL_WP_MUX_SCALE; REAL_LT_MUL; REAL_LT_01; IMP_IMP] THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP (ONCE_REWRITE_RULE
   [TAUT `a /\ b /\ c /\ d ==> e <=> b /\ c ==> a /\ d ==> e`]
   BEAL_ASYM_TRACKS_EQ)) THEN
  CONJ_TAC THENL [ASM_MESON_TAC[BEAL_GAUSS_ZOOM_U]; ALL_TAC] THEN
  X_GEN_TAC `tt:real` THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC BEAL_GAUSS_ZOOM_ASYM_SUB_SMUL THEN CONJ_TAC THEN
  REWRITE_TAC[ETA_AX] THENL
   [MP_TAC(INST [`&1`,`h:real`; `T`,`live:bool`;
                 `(\s (n:num). &0):idx->num->real`,`be:idx->num->real`]
      (SPEC_ALL BEAL_WP_MUX_FROZEN_SCALE));
    MP_TAC(INST [`&1`,`h:real`; `F`,`live:bool`;
                 `(\s (n:num). &0):idx->num->real`,`be:idx->num->real`]
      (SPEC_ALL BEAL_WP_MUX_FROZEN_SCALE))] THEN
  ASM_REWRITE_TAC[REAL_MUL_RZERO]);;

(* The bench: the baseline in a particular cold laboratory *)
let beal_gauss_zoom_bench = new_definition
 `beal_gauss_zoom_bench (k:K ring) (e:K->A) (S:beal_gsys) (Q:beal_gzoom)
                        (A:beal_env) (J:idx->bool) (D:idx->bool) (N:num)
                        (P:beal_wp_mux) (v:K->bool) (tt:real) =
    beal_wp_mux_baseline A J D N P (&1) tt
      (beal_gauss_zoom_cold_lab k e S Q v)
      (\i. &(beal_gauss_zoom_b Q i))`;;

(* From BEAL_GAUSS_ZOOM_NEAR_BID in the cold laboratory and                  *)
(* BEAL_WP_MUX_FROZEN_EQ.                                                    *)
let BEAL_GAUSS_ZOOM_ICE = prove
 (`!(k:K ring) (ka:A ring) A J D (N:num) P e (S:beal_gsys) (Q:beal_gzoom)
    v de be.
        beal_wp_mux k A J D N P /\
        FINITE (beal_cone_env_carrier A) /\ ~(beal_cone_env_carrier A = {}) /\
        FINITE J /\ FINITE D /\
        algebraically_closed_field ka /\ ring_char ka = 0 /\
        beal_gauss_system k ka e S /\ beal_gauss_zoom k S Q /\
        beal_gauss_system_valid k ka e S /\ v IN tr_arith_fin_place k
        ==> beal_asym_tracks (beal_gauss_zoom_u Q)
              (\tt y. beal_wp_mux_frozen k ka A J D N P (&1) de be T e S Q
                        tt y -
                      beal_gauss_zoom_bench k e S Q A J D N P v tt y)
              (beal_wp_mux_cost k v (&0) A J D N P
                 (beal_gauss_zoom_cold_lab k e S Q v) de -
               beal_wp_mux_correction k D N P v (&0) be)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_GAUSS_SYSTEM_BASE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_GAUSS_SYSTEM_NUMBER_FIELD) THEN
  MP_TAC(INST [`e:K->A`,`i:K->A`] (SPEC_ALL BEAL_GAUSS_ZOOM_COLD_LAB)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[beal_asym_tracks] THEN X_GEN_TAC `eps:real` THEN DISCH_TAC THEN
  MP_TAC(INST [`&0`,`kappa:real`; `&1`,`h:real`]
    (SPEC_ALL(INST_TYPE [`:J`,`:I`] BEAL_GAUSS_ZOOM_NEAR_BID))) THEN
  ASM_SIMP_TAC[REAL_LT_01] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `tt:real` THEN REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`T`;
    `beal_gauss_zoom_cold_lab (k:K ring) (e:K->A) (S:beal_gsys)
                              (Q:beal_gzoom) v`;
    `\i:J. &(beal_gauss_zoom_b (Q:beal_gzoom) i)`;
    `beal_gauss_system_arena (S:beal_gsys)`]) THEN
  ASM_SIMP_TAC[BEAL_GAUSS_ZOOM_COLD_LAB_ARENA] THEN ANTS_TAC THENL
   [EXISTS_TAC `&1` THEN REWRITE_TAC[REAL_LT_01; REAL_MUL_LID]; ALL_TAC] THEN
  REWRITE_TAC[beal_gauss_zoom_bench] THEN
  MATCH_MP_TAC(TAUT `(q <=> p) ==> p ==> q`) THEN
  MATCH_MP_TAC BEAL_ASYM_NEAR_CONG THEN
  ASM_SIMP_TAC[BEAL_DEG_EXPOSED_ASYM_SUB; BEAL_ASYM_EQ_REFL; ETA_AX;
    BEAL_WP_MUX_FROZEN_EQ]);;

(* From BEAL_GAUSS_ZOOM_ICE: the correction at kappa = 0 and beta = 0        *)
(* vanishes.                                                                 *)
let BEAL_GAUSS_ZOOM_ICE_0 = prove
 (`!(k:K ring) (ka:A ring) A J D (N:num) P e (S:beal_gsys) (Q:beal_gzoom)
    v de.
        beal_wp_mux k A J D N P /\
        FINITE (beal_cone_env_carrier A) /\ ~(beal_cone_env_carrier A = {}) /\
        FINITE J /\ FINITE D /\
        algebraically_closed_field ka /\ ring_char ka = 0 /\
        beal_gauss_system k ka e S /\ beal_gauss_zoom k S Q /\
        beal_gauss_system_valid k ka e S /\ v IN tr_arith_fin_place k
        ==> beal_asym_tracks (beal_gauss_zoom_u Q)
              (\tt y. beal_wp_mux_frozen k ka A J D N P (&1) de
                        (\s (n:num). &0) T e S Q tt y -
                      beal_gauss_zoom_bench k e S Q A J D N P v tt y)
              (beal_wp_mux_cost k v (&0) A J D N P
                 (beal_gauss_zoom_cold_lab k e S Q v) de)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o
    SPECL [`de:idx->real`; `(\s (n:num). &0):idx->num->real`] o
    MATCH_MP BEAL_GAUSS_ZOOM_ICE) THEN
  REWRITE_TAC[beal_wp_mux_correction; beal_wp_win_slope; REAL_MUL_RZERO;
              REAL_MUL_LZERO; SUM_0; REAL_ADD_LID; REAL_SUB_RZERO]);;

(* ------------------------------------------------------------------------- *)
(* With Bose universality.                                                   *)
(* ------------------------------------------------------------------------- *)

(* An EQUATION of the two sequences, from the law BEAL_UNIV_BOSE_MU_EQ and   *)
(* BEAL_WP_MUX_BASE_COST_CONGR.                                              *)
let BEAL_GAUSS_ZOOM_BENCH_WARM = prove
 (`!(k:K ring) (ka:A ring) A J D (N:num) (P:beal_wp_mux) e (S:beal_gsys)
    (Q:beal_gzoom) v0 v kappa (z:ZT) tt.
        algebraically_closed_field ka /\ ring_char ka = 0 /\
        beal_gauss_system k ka e S /\ beal_gauss_zoom k S Q /\
        beal_gauss_system_valid k ka e S /\
        v0 IN tr_arith_fin_place k /\ v IN tr_arith_fin_place k /\
        &0 < kappa /\ z IN beal_gauss_zoom_z Q v kappa
        ==> beal_gauss_zoom_bench k e S Q A J D N P v0 tt =
            beal_wp_mux_baseline A J D N P (&1) tt
              (beal_gauss_zoom_thermal_lab k e S Q v kappa z)
              (\i. &(beal_gauss_zoom_b Q i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[beal_gauss_zoom_bench; beal_wp_mux_baseline; FUN_EQ_THM] THEN
  X_GEN_TAC `y:J` THEN MATCH_MP_TAC BEAL_WP_MUX_BASE_COST_CONGR THEN
  X_GEN_TAC `si:beal_sector` THEN REWRITE_TAC[] THEN
  MP_TAC(INST [`v0:K->bool`,`v:K->bool`]
    (SPEC_ALL BEAL_GAUSS_ZOOM_COLD_LAB_ARENA)) THEN
  MP_TAC(SPEC_ALL BEAL_GAUSS_ZOOM_THERMAL_LAB_ARENA) THEN
  ASM_SMT_TAC[BEAL_UNIV_BOSE_MU_EQ; BEAL_GAUSS_ZOOM_COLD_LAB_PRICE;
    BEAL_GAUSS_ZOOM_THERMAL_LAB_PRICE; BEAL_GAUSS_ZOOM_T_POS; REAL_LT_DIV;
    BEAL_GAUSS_ZOOM_B_POS_REAL; BEAL_GAUSS_ZOOM_COLD; BEAL_GAUSS_ZOOM_PR;
    BEAL_SM_LAB; BEAL_GAUSS_ZOOM_COLD_LAB; BEAL_GAUSS_ZOOM_THERMAL_LAB]);;

(* From BEAL_GAUSS_ZOOM_NEAR_BID in the thermal laboratory,                  *)
(* BEAL_GAUSS_ZOOM_BENCH_WARM and BEAL_WP_MUX_WARM_EQ; the correction at     *)
(* beta = 0 is the dues.                                                     *)
let BEAL_GAUSS_ZOOM_MELT = prove
 (`!(k:K ring) (ka:A ring) A J D (N:num) P e (S:beal_gsys) (Q:beal_gzoom)
    v0 v kappa de eps.
        beal_wp_mux k A J D N P /\
        FINITE (beal_cone_env_carrier A) /\ ~(beal_cone_env_carrier A = {}) /\
        FINITE J /\ FINITE D /\
        algebraically_closed_field ka /\ ring_char ka = 0 /\
        beal_gauss_system k ka e S /\ beal_gauss_zoom k S Q /\
        beal_gauss_system_valid k ka e S /\
        v0 IN tr_arith_fin_place k /\ v IN tr_arith_fin_place k /\
        &0 < kappa /\ &0 < eps
        ==> eventually
             (\tt. !z:ZT.
                     z IN beal_gauss_zoom_z Q v kappa
                     ==> beal_asym_near (beal_gauss_zoom_u Q)
                           (\y. beal_wp_mux_warm k ka A J D N P (&1) de
                                  (\s (n:num). &0) T e S Q v kappa z tt y -
                                beal_gauss_zoom_bench k e S Q A J D N P v0
                                  tt y)
                           (beal_wp_mux_cost k v kappa A J D N P
                              (beal_gauss_zoom_thermal_lab k e S Q v kappa z)
                              de -
                            beal_wp_mux_dues k D P kappa v)
                           eps)
             at_posinfinity`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_GAUSS_SYSTEM_BASE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_GAUSS_SYSTEM_NUMBER_FIELD) THEN
  MP_TAC(INST
   [`&1`,`h:real`; `(\s (n:num). &0):idx->num->real`,`be:idx->num->real`]
   (SPEC_ALL(INST_TYPE [`:J`,`:I`] BEAL_GAUSS_ZOOM_NEAR_BID))) THEN
  ASM_REWRITE_TAC[REAL_LT_01] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `tt:real` THEN REWRITE_TAC[] THEN DISCH_TAC THEN
  X_GEN_TAC `z:ZT` THEN DISCH_TAC THEN
  MP_TAC(INST [`e:K->A`,`i:K->A`] (SPEC_ALL BEAL_GAUSS_ZOOM_THERMAL_LAB)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`T`;
    `beal_gauss_zoom_thermal_lab (k:K ring) (e:K->A) (S:beal_gsys)
                                 (Q:beal_gzoom) v kappa (z:ZT)`;
    `\i:J. &(beal_gauss_zoom_b (Q:beal_gzoom) i)`;
    `beal_gauss_system_arena (S:beal_gsys)`]) THEN
  ASM_SIMP_TAC[BEAL_GAUSS_ZOOM_THERMAL_LAB_ARENA] THEN ANTS_TAC THENL
   [EXISTS_TAC `&1` THEN REWRITE_TAC[REAL_LT_01; REAL_MUL_LID]; ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_GAUSS_ZOOM_BENCH_WARM; BEAL_WP_MUX_WARM_EQ;
    beal_wp_mux_correction; beal_wp_mux_dues; beal_wp_win_slope;
    REAL_MUL_RZERO; SUM_0; REAL_ADD_LID]);;

(* From BEAL_GAUSS_ZOOM_MELT, BEAL_GAUSS_ZOOM_ICE_0, BEAL_WP_MUX_WARM_LE and *)
(* BEAL_ASYM_TRACKS_LE; the dues vanish when every denominator is 1.         *)
let BEAL_GAUSS_ZOOM_DOMINANCE = prove
 (`!(k:K ring) (ka:A ring) A J D (N:num) P e (S:beal_gsys) (Q:beal_gzoom)
    v0 v kappa (z:ZT) de.
        beal_wp_mux k A J D N P /\
        FINITE (beal_cone_env_carrier A) /\ ~(beal_cone_env_carrier A = {}) /\
        FINITE J /\ FINITE D /\
        algebraically_closed_field ka /\ ring_char ka = 0 /\
        beal_gauss_system k ka e S /\ beal_gauss_zoom k S Q /\
        beal_gauss_system_valid k ka e S /\
        v0 IN tr_arith_fin_place k /\
        (!j. j IN D ==> beal_wp_win_d (beal_wp_mux_win P j) = ring_1 k) /\
        v IN tr_arith_fin_place k /\ &0 < kappa /\
        z IN beal_gauss_zoom_z Q v kappa
        ==> beal_wp_mux_cost k v kappa A J D N P
              (beal_gauss_zoom_thermal_lab k e S Q v kappa z) de <=
            beal_wp_mux_cost k v0 (&0) A J D N P
              (beal_gauss_zoom_cold_lab k e S Q v0) de`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_GAUSS_SYSTEM_NUMBER_FIELD) THEN
  SUBGOAL_THEN `beal_wp_mux_dues (k:K ring) D P kappa v = &0` ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_wp_mux_dues; SUM_EQ_0; ABSOLUTE_VALUE_1;
     TR_ARITH_FIN_PLACE_ABV; NUMBER_FIELD_IMP_FIELD; field; LIB_RLOG_1];
    ALL_TAC] THEN
  MATCH_MP_TAC(INST_TYPE [`:J`,`:I`] BEAL_ASYM_TRACKS_LE) THEN
  EXISTS_TAC `beal_gauss_zoom_u (Q:beal_gzoom)` THEN
  EXISTS_TAC
   `\tt (y:J).
       beal_wp_mux_warm (k:K ring) (ka:A ring) A J D N P (&1) de
         (\s (n:num). &0) T e (S:beal_gsys) (Q:beal_gzoom) v kappa (z:ZT)
         tt y -
       beal_gauss_zoom_bench k e S Q A J D N P v0 tt y` THEN
  EXISTS_TAC
   `\tt (y:J).
       beal_wp_mux_frozen (k:K ring) (ka:A ring) A J D N P (&1) de
         (\s (n:num). &0) T e (S:beal_gsys) (Q:beal_gzoom) tt y -
       beal_gauss_zoom_bench k e S Q A J D N P v0 tt y` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_GAUSS_ZOOM_U];
    REWRITE_TAC[beal_asym_tracks] THEN X_GEN_TAC `eps:real` THEN
    DISCH_TAC THEN
    MP_TAC(SPEC_ALL BEAL_GAUSS_ZOOM_MELT) THEN
    ASM_SMT_TAC[EVENTUALLY_MONO];
    MATCH_MP_TAC BEAL_GAUSS_ZOOM_ICE_0 THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[BEAL_GAUSS_ZOOM_ASYM_LE_SUB; ETA_AX; BEAL_WP_MUX_WARM_LE]]);;

(* ------------------------------------------------------------------------- *)
(* The page of a protocol and the sheet.                                     *)
(* ------------------------------------------------------------------------- *)

(* The conditions of the page, the last five named by their projections of   *)
(* Beal/beal_window_protocol_page.ml: the boundedness of the price from the  *)
(* sensor formula (BEAL_WP_SENSOR_FORMULA, its second part by                *)
(* BEAL_WP_MUX_BOUNDED_APPLY, at the phantom type I; it is used again for    *)
(* BEAL_GAUSS_ZOOM_PAGE_PF, at the index type J of the zoom);                *)
(* the equality of the cold prices from BEAL_GAUSS_ZOOM_ICE_NET;             *)
(* BEAL_GAUSS_ZOOM_PAGE_DOM, _HOM from BEAL_GAUSS_ZOOM_DOMINANCE,            *)
(* _HOMOGENEOUS; BEAL_GAUSS_ZOOM_PAGE_COLD_SCALE, _THERMAL_SCALE from        *)
(* BEAL_GAUSS_ZOOM_COVARY; BEAL_GAUSS_ZOOM_PAGE_PF from                      *)
(* BEAL_WP_MUX_TRANSMIT with BEAL_GAUSS_ZOOM_ICE, _ICE_0, _MELT.             *)
let BEAL_GAUSS_ZOOM_PAGE = prove
 (`!(k:K ring) (ka:A ring) A J D (N:num) P e (S:beal_gsys) (Q:beal_gzoom).
        beal_wp_mux k A J D N P /\
        FINITE (beal_cone_env_carrier A) /\ ~(beal_cone_env_carrier A = {}) /\
        FINITE J /\ FINITE D /\
        algebraically_closed_field ka /\ ring_char ka = 0 /\
        beal_gauss_system k ka e S /\ beal_gauss_zoom k S Q /\
        beal_gauss_system_valid k ka e S
        ==> beal_gauss_zoom_page (:I) k e S Q A J D N P`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_GAUSS_SYSTEM_BASE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_GAUSS_SYSTEM_NUMBER_FIELD) THEN
  SUBGOAL_THEN
   `beal_wp_mux_bounded (:B) (:I) (k:K ring) A J D N P /\
    beal_wp_mux_bounded (:B) (:J) (k:K ring) A J D N P`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_WP_SENSOR_FORMULA];
    ALL_TAC] THEN
  REWRITE_TAC[beal_gauss_zoom_page] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_WP_MUX_BOUNDED_APPLY THEN ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN
    MP_TAC(INST [`v':K->bool`,`v:K->bool`; `&1`,`h:real`]
      (SPEC_ALL BEAL_GAUSS_ZOOM_ICE_NET)) THEN
    MP_TAC(INST [`&1`,`h:real`] (SPEC_ALL BEAL_GAUSS_ZOOM_ICE_NET)) THEN
    ASM_SMT_TAC[BEAL_ASYM_TRACKS_EQ; BEAL_ASYM_EQ_REFL;
      BEAL_GAUSS_ZOOM_U];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_GAUSS_ZOOM_DOMINANCE];
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN
    MP_TAC(INST
     [`\(v:K->bool) (z:ZT).
          beal_wp_mux_cost (k:K ring) v0 (&0) A J D N P
            (beal_gauss_zoom_cold_lab k (e:K->A) (S:beal_gsys) (Q:beal_gzoom)
               v0) (\s. &0) -
          beal_wp_mux_cost k v kappa A J D N P
            (beal_gauss_zoom_thermal_lab k e S Q v kappa z) (\s. &0)`,
      `g:(K->bool)->ZT->real`;
      `beal_wp_mux_cost (k:K ring) v0 (&0) A J D N P
         (beal_gauss_zoom_cold_lab k (e:K->A) (S:beal_gsys) (Q:beal_gzoom) v0)
         (beal_wp_mux_discount P kappa) -
       beal_wp_mux_cost k v0 (&0) A J D N P
         (beal_gauss_zoom_cold_lab k e S Q v0) (\s. &0)`,`a:real`]
     (SPEC_ALL BEAL_WP_MUX_TRANSMIT)) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC; ALL_TAC] THENL
     [X_GEN_TAC `v:K->bool` THEN DISCH_TAC THEN
      MATCH_MP_TAC BEAL_MEAN_BDD_SUB THEN
      REWRITE_TAC[BEAL_MEAN_BDD_CONST; beal_mean_bdd] THEN
      MP_TAC(SPEC_ALL(INST_TYPE [`:J`,`:I`] BEAL_WP_MUX_BOUNDED_APPLY)) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL
       [`v:K->bool`; `kappa:real`; `(\s. &0):idx->real`]) THEN
      ASM_SMT_TAC[BEAL_GAUSS_ZOOM_THERMAL_LAB];
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `(v:K->bool) IN tr_arith_fin_place k` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      MP_TAC(INST
       [`v0:K->bool`,`v:K->bool`; `(\s. &0):idx->real`,`de:idx->real`]
       (SPEC_ALL BEAL_GAUSS_ZOOM_ICE_0)) THEN
      ASM_REWRITE_TAC[beal_asym_tracks] THEN
      DISCH_THEN(MP_TAC o SPEC `eps / &2`) THEN
      MP_TAC(INST [`(\s. &0):idx->real`,`de:idx->real`; `eps / &2`,`eps:real`]
        (SPEC_ALL BEAL_GAUSS_ZOOM_MELT)) THEN
      ASM_REWRITE_TAC[REAL_HALF; IMP_IMP; GSYM EVENTUALLY_AND] THEN
      MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
      X_GEN_TAC `tt:real` THEN REWRITE_TAC[] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "melt") (LABEL_TAC "ice")) THEN
      X_GEN_TAC `z:ZT` THEN DISCH_TAC THEN
      REMOVE_THEN "melt" (MP_TAC o SPEC `z:ZT`) THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "ice" (fun th ->
        DISCH_THEN(MP_TAC o MATCH_MP BEAL_ASYM_NEAR_DIFF o CONJ th)) THEN
      REWRITE_TAC[REAL_ARITH `c - (t - d):real = c - t + d`];
      REPEAT GEN_TAC THEN DISCH_TAC THEN
      MP_TAC(INST
       [`v0:K->bool`,`v:K->bool`; `(\s. &0):idx->real`,`de:idx->real`]
       (SPEC_ALL BEAL_GAUSS_ZOOM_ICE_0)) THEN
      MP_TAC(INST [`v0:K->bool`,`v:K->bool`;
          `beal_wp_mux_discount (P:beal_wp_mux) kappa`,`de:idx->real`;
          `beal_wp_mux_beta (k:K ring) A N P kappa alpha sg`,
          `be:idx->num->real`] (SPEC_ALL BEAL_GAUSS_ZOOM_ICE)) THEN
      ASM_REWRITE_TAC[IMP_IMP] THEN
      DISCH_THEN(MP_TAC o MATCH_MP BEAL_ASYM_TRACKS_DIFF) THEN
      MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
      REWRITE_TAC[beal_wp_mux_correction; beal_wp_mux_offset;
                  beal_wp_win_slope; REAL_MUL_LZERO; REAL_ADD_RID] THEN
      REAL_ARITH_TAC;
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `v:K->bool` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN AP_TERM_TAC THEN
      ASM_SMT_TAC[BEAL_GAUSS_ZOOM_MEAN; BEAL_MEAN_SUB; BEAL_MEAN_CONST]];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_GAUSS_ZOOM_HOMOGENEOUS];
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN MATCH_MP_TAC BEAL_GAUSS_ZOOM_COVARY THEN
    ASM_SMT_TAC[BEAL_GAUSS_ZOOM_COLD_LAB_ARENA; BEAL_GAUSS_ZOOM_COLD_LAB];
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN MATCH_MP_TAC BEAL_GAUSS_ZOOM_COVARY THEN
    ASM_SMT_TAC[BEAL_GAUSS_ZOOM_THERMAL_LAB_ARENA;
      BEAL_GAUSS_ZOOM_THERMAL_LAB]]);;

(* The sheet: the window protocol of a zoom of a valid Gauss system, from    *)
(* BEAL_GAUSS_ZOOM_PAGE.                                                     *)
let BEAL_GAUSS_ZOOM_SHEET = prove
 (`!(k:K ring) (ka:A ring) e (S:beal_gsys) (Q:beal_gzoom).
        algebraically_closed_field ka /\ ring_char ka = 0 /\
        beal_gauss_system k ka e S /\ beal_gauss_zoom k S Q /\
        beal_gauss_system_valid k ka e S
        ==> beal_gauss_zoom_window_protocol (:I) k e S Q`,
  ASM_SMT_TAC[beal_gauss_zoom_window_protocol; BEAL_GAUSS_ZOOM_PAGE]);;

type_invention_error := false;;
