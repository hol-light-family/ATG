(* ========================================================================= *)
(* From the window protocol of a zoom (Beal/beal_window_protocol_page.ml) to *)
(* a pricing system: the frame of the pool                                   *)
(* (Beal/beal_window_price_candidate.ml) is OK at every literal test         *)
(* (matched by a solo protocol, Beal/beal_window_price_solo.ml; its grid,    *)
(* Beal/beal_window_price_grid.ml, gives the product formula at all scales), *)
(* and BEAL_WP_FRAME_REDUCE (Beal/beal_window_price_reduce.ml) then gives    *)
(* the system.                                                               *)
(*                                                                           *)
(* The theorems (the file has no definition):                                *)
(*   BEAL_WP_POOL_STRETCH, _STRETCH_V, _HOMOGENEOUS, _SAME, _HOM, _DOM       *)
(*                           single-scale properties                         *)
(*   BEAL_WP_POOL_COLD_GRID, _WARM_GRID, _DISCOUNT_GRID, _GAP_GRID,          *)
(*   _FINAL_GAP              the costs of the packed protocol                *)
(*   BEAL_WP_POOL_LITERAL    the frame of the pool is OK at every literal    *)
(*                           test                                            *)
(*   BEAL_WP_EXISTS_SYSTEM_OF_SHEET                                          *)
(*                           the pricing system of a zoom with the window    *)
(*                           protocol                                        *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The Gauss system and its zoom are S:beal_gsys, Q:beal_gzoom with        *)
(*   beal_gauss_system k ka i S, beal_gauss_zoom k S Q, ring_char ka = 0,    *)
(*   algebraically_closed_field ka, as in                                    *)
(*   Beal/beal_window_price_candidate.ml; v0 is a finite place.              *)
(* - That the zoom has the window protocol is the hypothesis                 *)
(*   beal_gauss_zoom_window_protocol (:I) k i S Q                            *)
(*   (Beal/beal_window_protocol_page.ml; the statements are polymorphic in   *)
(*   its phantom type I, which is not related to the types of the            *)
(*   laboratories).                                                          *)
(* - The solo protocol is P:beal_wp_mux with                                 *)
(*   FINITE D /\ beal_wp_mux k A {ixunit} D 1 P; that P matches the test t   *)
(*   is beal_wp_test k A t /\ beal_wp_mux_match (:B) (:J) k A D P t. THE     *)
(*   TYPES: the match is used at the laboratories of the zoom                *)
(*   (beal_wp_pool_frozen, beal_wp_pool_scaled_warm, the cold and thermal    *)
(*   laboratories), which all have the arena type B of the system and the    *)
(*   outer index type J of the zoom; so the phantom types of the match are   *)
(*   (:B) (:J), and the system of BEAL_WP_EXISTS_SYSTEM_OF_SHEET is          *)
(*   beal_wp_system (:B) (:J) k .. . One pair of types suffices everywhere   *)
(*   in the file.                                                            *)
(* - A factor is g:real with &0 < g; the sheets of the grid are the codes    *)
(*   of beal_wp_mux_window_protocol D n and sums over them are sum (..);     *)
(*   the discount 0 is \j. &0 on the sensors of P and \F'. &0 on those of    *)
(*   the grid; a finite set of finite places is V with                       *)
(*   FINITE V /\ V SUBSET tr_arith_fin_place k.                              *)
(* - The profile laws (BEAL_WP_POOL_DISCOUNT_GRID, _GAP_GRID, _FINAL_GAP,    *)
(*   _LITERAL, BEAL_WP_EXISTS_SYSTEM_OF_SHEET): the statements have the      *)
(*   typing only; their file Beal/beal_profile_existence.ml has its needs    *)
(*   line below (the law itself is used by the files below:                  *)
(*   BEAL_WP_MUX_MATCH_DISCOUNT_LE of Beal/beal_window_price_solo.ml,        *)
(*   BEAL_WP_TEST_PRICE_COST_BDD of Beal/beal_window_price_candidate.ml,     *)
(*   BEAL_WP_FRAME_REDUCE of Beal/beal_window_price_reduce.ml).              *)
(* - BEAL_WP_EXISTS_SYSTEM_OF_SHEET names the system (the triple C, W, v0    *)
(*   of the frame of the pool), as BEAL_WP_FRAME_REDUCE and                  *)
(*   BEAL_WP_FRAME_ASSEMBLE do, at the phantom types (:B) (:J) that the      *)
(*   proof builds.                                                           *)
(* - BEAL_WP_POOL_STRETCH_V and BEAL_WP_POOL_WARM_GRID do not mention v0.    *)
(* Inputs: Beal/beal_window_price_grid.ml (beal_wp_mux_grid,                 *)
(* beal_wp_mux_factor, beal_wp_mux_stretch, BEAL_WP_MUX_COST_GRID,           *)
(* BEAL_WP_MUX_FEE_GRID, beal_wp_mux_grid_fee,                               *)
(* BEAL_WP_MUX_MATCH_LIMIT_GRID_FEE; through it                              *)
(* Beal/beal_window_price_solo.ml, Beal/beal_window_protocol_page.ml,        *)
(* Beal/beal_window_price_reduce.ml), Beal/beal_window_price_candidate.ml    *)
(* (beal_wp_pool_frozen, beal_wp_pool_scaled_warm, beal_wp_pool_thermal,     *)
(* beal_wp_pool_gap, BEAL_WP_POOL_GAP_BDD, beal_wp_pool_frame,               *)
(* BEAL_WP_POOL_OK). Uses the profile laws.                                  *)
(* Used in Beal/beal_window_price_existence.ml                               *)
(* (BEAL_WP_EXISTS_SYSTEM_OF_VALID, from BEAL_GAUSS_ZOOM_SHEET and           *)
(* BEAL_WP_EXISTS_SYSTEM_OF_SHEET).                                          *)
(* Proofs (three statements). BEAL_WP_POOL_DISCOUNT_GRID:                    *)
(* BEAL_WP_MUX_COST_GRID at de = beal_wp_mux_discount P kappa (the discount  *)
(* of the grid at ixpair i f is that of P at i: BEAL_WP_MUX_GRID_CLAUSES),   *)
(* then for each sheet BEAL_WP_POOL_STRETCH and                              *)
(* BEAL_WP_MUX_MATCH_DISCOUNT_LE at the laboratory beal_wp_pool_frozen,      *)
(* SUM_LE.                                                                   *)
(* BEAL_WP_POOL_GAP_GRID: BEAL_GAUSS_ZOOM_PAGE_PF for the grid protocol (its *)
(* typing is BEAL_WP_MUX_GRID; covered from BEAL_WP_MUX_MATCH_WIN), then     *)
(* BEAL_WP_POOL_COLD_GRID, _WARM_GRID, _DISCOUNT_GRID, BEAL_WP_MUX_FEE_GRID, *)
(* unfold beal_wp_pool_gap and exchange the two finite sums                  *)
(* (BEAL_WP_POOL_SUM_GAP, by SUM_SWAP). BEAL_WP_POOL_FINAL_GAP:              *)
(* BEAL_WP_FACTOR_MEAN_LE with the template beal_wp_mux_ratio_prod D P on    *)
(* the sheets (positive: BEAL_WP_MUX_RATIO_PROD_POS; nonempty and finite:    *)
(* BEAL_WP_MUX_WINDOW_PROTOCOL_FINITE), BEAL_WP_POOL_GAP_BDD,                *)
(* BEAL_WP_POOL_GAP_GRID for every n, and the limit                          *)
(* BEAL_WP_MUX_MATCH_LIMIT_GRID_FEE (REALLIM_LBOUND).                        *)
(* Lemma: BEAL_WP_POOL_SUM_GAP (the exchange of the two finite sums in       *)
(* BEAL_WP_POOL_GAP_GRID, for arbitrary index types).                        *)
(* Arithmetic priority: real. The only natural number is n:num (annotated).  *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_window_price_grid.ml";;
needs "Beal/beal_window_price_candidate.ml";;
needs "Beal/beal_profile_existence.ml";;     (* the profile laws *)
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The pool: single-scale properties.                                        *)
(* ------------------------------------------------------------------------- *)

let BEAL_WP_POOL_STRETCH = prove
 (`!(k:K ring) (ka:A ring) i (S:beal_gsys) (Q:beal_gzoom) v0 A D P g de.
        beal_gauss_system k ka i S /\ beal_gauss_zoom k S Q /\
        ring_char ka = 0 /\ algebraically_closed_field ka /\
        v0 IN tr_arith_fin_place k /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        FINITE D /\ beal_wp_mux k A {ixunit} D 1 P /\
        beal_gauss_zoom_window_protocol (:I) k i S Q /\
        &0 < g
        ==> beal_wp_mux_cost k v0 (&0) A {ixunit} D 1
              (beal_wp_mux_stretch P g)
              (beal_gauss_zoom_cold_lab k i S Q v0) de =
            g * beal_wp_mux_cost k v0 (&0) A {ixunit} D 1 P
                  (beal_wp_pool_frozen k i S Q v0 g) de`,
  ASM_SMT_TAC[BEAL_GAUSS_ZOOM_WINDOW_PROTOCOL_PAGE; FINITE_SING;
    BEAL_GAUSS_ZOOM_PAGE_COLD_SCALE; beal_wp_pool_frozen; beal_wp_mux_stretch;
    REAL_MUL_ASSOC; REAL_MUL_RINV; REAL_MUL_LID]);;

let BEAL_WP_POOL_STRETCH_V = prove
 (`!(k:K ring) (ka:A ring) i (S:beal_gsys) (Q:beal_gzoom) A D P g v kappa z.
        beal_gauss_system k ka i S /\ beal_gauss_zoom k S Q /\
        ring_char ka = 0 /\ algebraically_closed_field ka /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        FINITE D /\ beal_wp_mux k A {ixunit} D 1 P /\
        beal_gauss_zoom_window_protocol (:I) k i S Q /\
        &0 < g /\ v IN tr_arith_fin_place k /\ &0 < kappa /\
        z IN beal_gauss_zoom_z Q v kappa
        ==> beal_wp_mux_cost k v kappa A {ixunit} D 1
              (beal_wp_mux_stretch P g)
              (beal_gauss_zoom_thermal_lab k i S Q v kappa z) (\j. &0) =
            g * beal_wp_mux_cost k v kappa A {ixunit} D 1 P
                  (beal_wp_pool_scaled_warm k i S Q v kappa g z) (\j. &0)`,
  ASM_SMT_TAC[BEAL_GAUSS_ZOOM_WINDOW_PROTOCOL_PAGE; FINITE_SING;
    BEAL_GAUSS_ZOOM_PAGE_THERMAL_SCALE; beal_wp_pool_scaled_warm;
    beal_wp_mux_stretch; REAL_MUL_ASSOC; REAL_MUL_RINV; REAL_MUL_LID]);;

let BEAL_WP_POOL_HOMOGENEOUS = prove
 (`!(k:K ring) (ka:A ring) i (S:beal_gsys) (Q:beal_gzoom) v0 A D P a.
        beal_gauss_system k ka i S /\ beal_gauss_zoom k S Q /\
        ring_char ka = 0 /\ algebraically_closed_field ka /\
        v0 IN tr_arith_fin_place k /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        FINITE D /\ beal_wp_mux k A {ixunit} D 1 P /\
        beal_gauss_zoom_window_protocol (:I) k i S Q /\
        &0 < a
        ==> beal_wp_mux_cost k v0 (&0) A {ixunit} D 1
              (beal_wp_mux_scale P a (&1))
              (beal_gauss_zoom_cold_lab k i S Q v0) (\j. &0) =
            a * beal_wp_mux_cost k v0 (&0) A {ixunit} D 1 P
                  (beal_gauss_zoom_cold_lab k i S Q v0) (\j. &0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(INST [`{ixunit}`,`J:idx->bool`; `1`,`N:num`; `v0:K->bool`,`v:K->bool`;
               `\j:idx. &0`,`de:idx->real`; `a:real`,`g:real`]
    (SPEC_ALL BEAL_GAUSS_ZOOM_PAGE_HOM)) THEN
  ASM_SIMP_TAC[BEAL_GAUSS_ZOOM_WINDOW_PROTOCOL_PAGE; FINITE_SING;
               REAL_MUL_RZERO]);;

let BEAL_WP_POOL_SAME = prove
 (`!(k:K ring) (ka:A ring) i (S:beal_gsys) (Q:beal_gzoom) v0 A D P t g.
        beal_gauss_system k ka i S /\ beal_gauss_zoom k S Q /\
        ring_char ka = 0 /\ algebraically_closed_field ka /\
        v0 IN tr_arith_fin_place k /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        FINITE D /\ beal_wp_mux k A {ixunit} D 1 P /\
        beal_gauss_zoom_window_protocol (:I) k i S Q /\
        beal_wp_test k A t /\ beal_wp_mux_match (:B) (:J) k A D P t /\
        beal_wp_test_taps t /\ &0 < g
        ==> beal_sm_test_price k v0 (&0)
              (beal_wp_pool_frozen k i S Q v0 g) A t =
            beal_sm_test_price k v0 (&0)
              (beal_gauss_zoom_cold_lab k i S Q v0) A t`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM BEAL_WP_MUX_MATCH_COST_0; BEAL_WP_POOL_FROZEN;
               BEAL_GAUSS_ZOOM_COLD_LAB] THEN
  MATCH_MP_TAC(REAL_FIELD
   `!g x y. &0 < g /\ g * x = g * y ==> x = y`) THEN
  EXISTS_TAC `g:real` THEN
  MP_TAC(INST [`g:real`,`a:real`] (SPEC_ALL BEAL_WP_POOL_HOMOGENEOUS)) THEN
  MP_TAC(INST [`\j:idx. &0`,`de:idx->real`] (SPEC_ALL BEAL_WP_POOL_STRETCH)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
  REWRITE_TAC[beal_wp_mux_stretch] THEN MATCH_MP_TAC BEAL_WP_MUX_EQ_COST THEN
  MATCH_MP_TAC BEAL_WP_MUX_SOLO_SCALE_EMPTY THEN
  ASM_SMT_TAC[BEAL_WP_MUX_MATCH_WIN; beal_wp_test_taps]);;

let BEAL_WP_POOL_HOM = prove
 (`!(k:K ring) (ka:A ring) i (S:beal_gsys) (Q:beal_gzoom) v0 A D P t a g.
        beal_gauss_system k ka i S /\ beal_gauss_zoom k S Q /\
        ring_char ka = 0 /\ algebraically_closed_field ka /\
        v0 IN tr_arith_fin_place k /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        FINITE D /\ beal_wp_mux k A {ixunit} D 1 P /\
        beal_gauss_zoom_window_protocol (:I) k i S Q /\
        beal_wp_test k A t /\ beal_wp_mux_match (:B) (:J) k A D P t /\
        &0 < a /\ &0 < g
        ==> beal_sm_test_price k v0 (&0)
              (beal_wp_pool_frozen k i S Q v0 g) A (beal_wp_test_scale a t) =
            a * beal_sm_test_price k v0 (&0)
                  (beal_wp_pool_frozen k i S Q v0 g) A t`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM BEAL_WP_MUX_MATCH_COST_0; GSYM BEAL_WP_MUX_MATCH_SCALED;
               BEAL_WP_POOL_FROZEN] THEN
  MATCH_MP_TAC(REAL_FIELD
   `!g a x y. &0 < g /\ g * x = a * (g * y) ==> x = a * y`) THEN
  EXISTS_TAC `g:real` THEN ASM_SMT_TAC[BEAL_WP_POOL_STRETCH; BEAL_WP_MUX_SCALE;
    beal_wp_mux_stretch; BEAL_WP_POOL_HOMOGENEOUS; BEAL_WP_MUX_EQ_COST;
    BEAL_WP_MUX_SOLO_SCALE_COMM; REAL_LT_INV_EQ]);;

let BEAL_WP_POOL_DOM = prove
 (`!(k:K ring) (ka:A ring) i (S:beal_gsys) (Q:beal_gzoom) v0 A D P t
    v kappa g z.
        beal_gauss_system k ka i S /\ beal_gauss_zoom k S Q /\
        ring_char ka = 0 /\ algebraically_closed_field ka /\
        v0 IN tr_arith_fin_place k /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        FINITE D /\ beal_wp_mux k A {ixunit} D 1 P /\
        beal_gauss_zoom_window_protocol (:I) k i S Q /\
        beal_wp_test k A t /\ beal_wp_mux_match (:B) (:J) k A D P t /\
        beal_wp_test_pure k t /\
        v IN tr_arith_fin_place k /\ &0 < kappa /\ &0 < g /\
        z IN beal_gauss_zoom_z Q v kappa
        ==> beal_sm_test_price k v kappa
              (beal_wp_pool_scaled_warm k i S Q v kappa g z) A t <=
            beal_sm_test_price k v0 (&0)
              (beal_wp_pool_frozen k i S Q v0 g) A t`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM BEAL_WP_MUX_MATCH_COST_0; BEAL_WP_POOL_FROZEN;
               BEAL_WP_POOL_SCALED_WARM] THEN
  GEN_REWRITE_TAC I
   [GSYM(MATCH_MP REAL_LE_LMUL_EQ (ASSUME `&0 < g`))] THEN
  ASM_SMT_TAC[BEAL_WP_POOL_STRETCH; BEAL_WP_POOL_STRETCH_V; beal_wp_mux_stretch;
    BEAL_GAUSS_ZOOM_WINDOW_PROTOCOL_PAGE; FINITE_SING; BEAL_WP_MUX_SCALE;
    BEAL_GAUSS_ZOOM_PAGE_DOM; BEAL_WP_MUX_WIN_SCALE; BEAL_WP_MUX_MATCH_WIN;
    beal_wp_test_pure]);;

(* ------------------------------------------------------------------------- *)
(* Costs of the packed protocol: on each sheet a new unit of measurement,    *)
(* given by that sheet's scale factor.                                       *)
(* ------------------------------------------------------------------------- *)

let BEAL_WP_POOL_COLD_GRID = prove
 (`!(k:K ring) (ka:A ring) i (S:beal_gsys) (Q:beal_gzoom) v0 A D P t g
    (n:num).
        beal_gauss_system k ka i S /\ beal_gauss_zoom k S Q /\
        ring_char ka = 0 /\ algebraically_closed_field ka /\
        v0 IN tr_arith_fin_place k /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        FINITE D /\ beal_wp_mux k A {ixunit} D 1 P /\
        beal_gauss_zoom_window_protocol (:I) k i S Q /\
        beal_wp_test k A t /\ beal_wp_mux_match (:B) (:J) k A D P t /\
        &0 < g
        ==> beal_wp_mux_cost k v0 (&0) A (beal_wp_mux_window_protocol D n)
              (ixsigma D (beal_wp_mux_fiber D n)) (n + 1)
              (beal_wp_mux_grid D P g n)
              (beal_gauss_zoom_cold_lab k i S Q v0) (\F'. &0) =
            sum (beal_wp_mux_window_protocol D n)
                (\s. beal_wp_mux_factor D P g s *
                     beal_sm_test_price k v0 (&0)
                       (beal_wp_pool_frozen k i S Q v0
                          (beal_wp_mux_factor D P g s)) A t)`,
  ASM_SIMP_TAC[BEAL_WP_MUX_COST_GRID; BEAL_GAUSS_ZOOM_COLD_LAB;
    BEAL_WP_POOL_STRETCH; BEAL_WP_MUX_FACTOR_POS; BEAL_WP_MUX_MATCH_COST_0;
    BEAL_WP_POOL_FROZEN]);;

let BEAL_WP_POOL_WARM_GRID = prove
 (`!(k:K ring) (ka:A ring) i (S:beal_gsys) (Q:beal_gzoom) A D P t g (n:num)
    v kappa.
        beal_gauss_system k ka i S /\ beal_gauss_zoom k S Q /\
        ring_char ka = 0 /\ algebraically_closed_field ka /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        FINITE D /\ beal_wp_mux k A {ixunit} D 1 P /\
        beal_gauss_zoom_window_protocol (:I) k i S Q /\
        beal_wp_test k A t /\ beal_wp_mux_match (:B) (:J) k A D P t /\
        &0 < g /\ v IN tr_arith_fin_place k /\ &0 < kappa
        ==> beal_gauss_zoom_mean Q v kappa
              (\z. beal_wp_mux_cost k v kappa A
                     (beal_wp_mux_window_protocol D n)
                     (ixsigma D (beal_wp_mux_fiber D n)) (n + 1)
                     (beal_wp_mux_grid D P g n)
                     (beal_gauss_zoom_thermal_lab k i S Q v kappa z)
                     (\F'. &0)) =
            sum (beal_wp_mux_window_protocol D n)
                (\s. beal_wp_mux_factor D P g s *
                     beal_wp_pool_thermal k i S Q v kappa
                       (beal_wp_mux_factor D P g s) A t)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_GAUSS_ZOOM_MEAN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[beal_wp_pool_thermal; BEAL_WP_TEST_PRICE_MEAN_COST;
    GSYM BEAL_MEAN_MUL; GSYM BEAL_MEAN_SUM;
    BEAL_WP_MUX_WINDOW_PROTOCOL_FINITE] THEN
  MATCH_MP_TAC BEAL_MEAN_LOCAL THEN
  EXISTS_TAC `beal_gauss_zoom_z (Q:beal_gzoom) v kappa` THEN
  ASM_SIMP_TAC[BEAL_WP_MUX_COST_GRID; BEAL_GAUSS_ZOOM_THERMAL_LAB;
    BEAL_WP_POOL_STRETCH_V; BEAL_WP_MUX_FACTOR_POS; BEAL_WP_MUX_MATCH_COST_0;
    BEAL_WP_POOL_SCALED_WARM]);;

let BEAL_WP_POOL_DISCOUNT_GRID = prove
 (`!(k:K ring) (ka:A ring) i (S:beal_gsys) (Q:beal_gzoom) v0 A D P t g
    (n:num) kappa.
        beal_gauss_system k ka i S /\ beal_gauss_zoom k S Q /\
        ring_char ka = 0 /\ algebraically_closed_field ka /\
        v0 IN tr_arith_fin_place k /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        FINITE D /\ beal_wp_mux k A {ixunit} D 1 P /\
        beal_gauss_zoom_window_protocol (:I) k i S Q /\
        beal_wp_test k A t /\ beal_wp_mux_match (:B) (:J) k A D P t /\
        &0 < g /\ &0 < kappa
        ==> beal_wp_mux_cost k v0 (&0) A (beal_wp_mux_window_protocol D n)
              (ixsigma D (beal_wp_mux_fiber D n)) (n + 1)
              (beal_wp_mux_grid D P g n)
              (beal_gauss_zoom_cold_lab k i S Q v0)
              (beal_wp_mux_discount (beal_wp_mux_grid D P g n) kappa) <=
            sum (beal_wp_mux_window_protocol D n)
                (\s. beal_wp_mux_factor D P g s *
                     beal_sm_test_price k v0 (&0)
                       (beal_wp_pool_frozen k i S Q v0
                          (beal_wp_mux_factor D P g s)) A
                       (beal_wp_test_discount kappa t))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_wp_mux_discount (beal_wp_mux_grid D (P:beal_wp_mux) g n) kappa =
    (\F'. beal_wp_mux_discount P kappa (ixfst F'))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; beal_wp_mux_discount; BEAL_WP_MUX_GRID_CLAUSES];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `v0:K->bool`; `&0`; `A:beal_env`;
                 `D:idx->bool`; `P:beal_wp_mux`; `g:real`;
                 `beal_gauss_zoom_cold_lab (k:K ring) (i:K->A) (S:beal_gsys)
                                           (Q:beal_gzoom) v0`;
                 `beal_wp_mux_discount (P:beal_wp_mux) kappa`; `n:num`]
         BEAL_WP_MUX_COST_GRID) THEN
  ASM_SIMP_TAC[BEAL_GAUSS_ZOOM_COLD_LAB] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC SUM_LE THEN
  ASM_SIMP_TAC[BEAL_WP_MUX_WINDOW_PROTOCOL_FINITE] THEN
  X_GEN_TAC `s:idx` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[BEAL_WP_POOL_STRETCH; BEAL_WP_MUX_FACTOR_POS] THEN
  ASM_SMT_TAC[REAL_LE_LMUL; BEAL_WP_MUX_FACTOR_POS;
    BEAL_WP_MUX_MATCH_DISCOUNT_LE; BEAL_WP_POOL_FROZEN]);;

(* The exchange of the two finite sums in BEAL_WP_POOL_GAP_GRID *)
let BEAL_WP_POOL_SUM_GAP = prove
 (`!(V:X->bool) (WP:Y->bool) (w:X->real) (c:Y->real) (a:Y->real)
    (b:X->Y->real) (d:Y->real).
        FINITE V /\ FINITE WP
        ==> sum WP (\s. c s * (sum V (\v. w v * (a s - b v s)) -
                               (d s - a s))) =
            sum V (\v. w v * (sum WP (\s. c s * a s) -
                              sum WP (\s. c s * b v s))) -
            (sum WP (\s. c s * d s) - sum WP (\s. c s * a s))`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `sum (WP:Y->bool)
        (\s. (c:Y->real) s * sum (V:X->bool)
                                 (\v. (w:X->real) v * (a s - b v s))) -
    (sum WP (\s. c s * (d:Y->real) s) - sum WP (\s. c s * a s))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[SUM_SUB; SUM_EQ];
    ALL_TAC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  TRANS_TAC EQ_TRANS
   `sum (V:X->bool)
        (\v. sum (WP:Y->bool)
                 (\s. (c:Y->real) s * ((w:X->real) v * (a s - b v s))))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM SUM_LMUL] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) SUM_SWAP o lhand o snd) THEN
    ASM_REWRITE_TAC[];
    ASM_SMT_TAC[SUM_EQ; SUM_SUB; SUM_LMUL]]);;

(* The weighted product formula for the grid's scale template times          *)
(* arbitrary g                                                               *)
let BEAL_WP_POOL_GAP_GRID = prove
 (`!(k:K ring) (ka:A ring) i (S:beal_gsys) (Q:beal_gzoom) v0 A D P t g
    (n:num) V kappa.
        beal_gauss_system k ka i S /\ beal_gauss_zoom k S Q /\
        ring_char ka = 0 /\ algebraically_closed_field ka /\
        v0 IN tr_arith_fin_place k /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        FINITE D /\ beal_wp_mux k A {ixunit} D 1 P /\
        beal_gauss_zoom_window_protocol (:I) k i S Q /\
        beal_wp_test k A t /\ beal_wp_mux_match (:B) (:J) k A D P t /\
        &0 < g /\
        FINITE V /\ V SUBSET tr_arith_fin_place k /\
        beal_wp_test_covered k V t /\ &0 < kappa
        ==> sum (beal_wp_mux_window_protocol D n)
                (\s. beal_wp_mux_factor D P g s *
                     beal_wp_pool_gap k i S Q v0 A t V kappa
                       (beal_wp_mux_factor D P g s)) <=
            sum (beal_wp_mux_window_protocol D n)
                (\s. beal_wp_mux_factor D P g s) *
            (kappa * beal_wp_mux_grid_fee k A D P n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `FINITE (beal_wp_mux_window_protocol D n) /\
    FINITE (ixsigma D (beal_wp_mux_fiber D n))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_WP_MUX_WINDOW_PROTOCOL_FINITE; TR_BASIC_FINITE_IXSIGMA;
     beal_wp_mux_fiber; FINITE_DELETE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_wp_mux_covered (k:K ring) (ixsigma D (beal_wp_mux_fiber D n))
      (beal_wp_mux_grid D P g n) V`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_wp_mux_covered; TR_BASIC_IN_IXSIGMA;
     BEAL_WP_MUX_GRID_CLAUSES; TR_BASIC_IXPAIR; BEAL_WP_MUX_MATCH_WIN;
     beal_wp_test_covered];
    ALL_TAC] THEN
  MP_TAC(INST
   [`beal_wp_mux_window_protocol D n`,`J:idx->bool`;
    `ixsigma D (beal_wp_mux_fiber D n)`,`D:idx->bool`; `n + 1`,`N:num`;
    `beal_wp_mux_grid D (P:beal_wp_mux) g n`,`P:beal_wp_mux`]
   (SPEC_ALL BEAL_GAUSS_ZOOM_PAGE_PF)) THEN
  ASM_SIMP_TAC[BEAL_GAUSS_ZOOM_WINDOW_PROTOCOL_PAGE; BEAL_WP_MUX_GRID] THEN
  MP_TAC(SPEC_ALL BEAL_WP_POOL_COLD_GRID) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[BEAL_WP_MUX_FEE_GRID] THEN
  MP_TAC(SPEC_ALL BEAL_WP_POOL_DISCOUNT_GRID) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!v:K->bool. v IN V ==> v IN tr_arith_fin_place k`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_WP_POOL_WARM_GRID] THEN
  REWRITE_TAC[beal_wp_pool_gap] THEN
  ASM_SIMP_TAC[BEAL_WP_POOL_SUM_GAP] THEN
  ASM_SMT_TAC[]);;

let BEAL_WP_POOL_FINAL_GAP = prove
 (`!(k:K ring) (ka:A ring) i (S:beal_gsys) (Q:beal_gzoom) v0 A D P t
    V kappa.
        beal_gauss_system k ka i S /\ beal_gauss_zoom k S Q /\
        ring_char ka = 0 /\ algebraically_closed_field ka /\
        v0 IN tr_arith_fin_place k /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        FINITE D /\ beal_wp_mux k A {ixunit} D 1 P /\
        beal_gauss_zoom_window_protocol (:I) k i S Q /\
        beal_wp_test k A t /\ beal_wp_mux_match (:B) (:J) k A D P t /\
        FINITE V /\ V SUBSET tr_arith_fin_place k /\
        beal_wp_test_covered k V t /\ &0 < kappa
        ==> beal_wp_factor_mean
              (\g. beal_wp_pool_gap k i S Q v0 A t V kappa g) <=
            kappa * beal_wp_test_fee k A t`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPEC `sequentially` REALLIM_LBOUND) THEN
  EXISTS_TAC `\n:num. kappa * beal_wp_mux_grid_fee (k:K ring) A D P n` THEN
  REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[REALLIM_LMUL; BEAL_WP_MUX_MATCH_LIMIT_GRID_FEE];
    ALL_TAC] THEN
  MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `n:num` THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC(INST_TYPE [`:idx`,`:I`] BEAL_WP_FACTOR_MEAN_LE) THEN
  MAP_EVERY EXISTS_TAC
   [`beal_wp_mux_window_protocol D n`;
    `\s. beal_wp_mux_ratio_prod D (P:beal_wp_mux) s`] THEN
  REWRITE_TAC[] THEN
  ASM_SIMP_TAC[BEAL_WP_MUX_WINDOW_PROTOCOL_FINITE;
               BEAL_WP_MUX_RATIO_PROD_POS] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_WP_POOL_GAP_BDD];
    REWRITE_TAC[beal_wp_mux_window_protocol; TR_BASIC_IXPI_EQ_EMPTY;
                NOT_EXISTS_THM; TAUT `~(a /\ b) <=> a ==> ~b`] THEN
    ASM_SMT_TAC[TR_BASIC_IN_IXNUMS];
    X_GEN_TAC `g:real` THEN DISCH_TAC THEN
    MP_TAC(SPEC_ALL BEAL_WP_POOL_GAP_GRID) THEN
    ASM_REWRITE_TAC[beal_wp_mux_factor]]);;

(* The frame of the pool is OK at every literal test *)
let BEAL_WP_POOL_LITERAL = prove
 (`!(k:K ring) (ka:A ring) i (S:beal_gsys) (Q:beal_gzoom) v0 A t.
        beal_gauss_system k ka i S /\ beal_gauss_zoom k S Q /\
        ring_char ka = 0 /\ algebraically_closed_field ka /\
        v0 IN tr_arith_fin_place k /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        beal_gauss_zoom_window_protocol (:I) k i S Q /\
        beal_wp_test k A t /\ beal_wp_test_literal t
        ==> beal_wp_frame_ok k (beal_wp_pool_frame k i S Q v0) A t`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL(INST_TYPE [`:J`,`:I`] BEAL_WP_MUX_EXISTS_MATCH)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `D:idx->bool`
   (X_CHOOSE_THEN `P:beal_wp_mux` STRIP_ASSUME_TAC)) THEN
  ASM_SIMP_TAC[BEAL_WP_POOL_OK; BEAL_WP_POOL_SAME; BEAL_WP_POOL_HOM;
    BEAL_WP_POOL_DOM; BEAL_WP_POOL_FINAL_GAP]);;

(* ------------------------------------------------------------------------- *)
(* The pricing system of a zoom with the window protocol.                    *)
(* ------------------------------------------------------------------------- *)

(* The system is named: the triple of the frame of the pool. Its phantom     *)
(* types are the arena type B of the Gauss system and the outer index type J *)
(* of the zoom.                                                              *)
let BEAL_WP_EXISTS_SYSTEM_OF_SHEET = prove
 (`!(k:K ring) (ka:A ring) i (S:beal_gsys) (Q:beal_gzoom) v0.
        beal_gauss_system k ka i S /\ beal_gauss_zoom k S Q /\
        ring_char ka = 0 /\ algebraically_closed_field ka /\
        v0 IN tr_arith_fin_place k /\
        beal_gauss_zoom_window_protocol (:I) k i S Q
        ==> beal_wp_system (:B) (:J) k
              (beal_wp_frame_c (beal_wp_pool_frame k i S Q v0),
               beal_wp_frame_w (beal_wp_pool_frame k i S Q v0),
               beal_wp_frame_v0 (beal_wp_pool_frame k i S Q v0))`,
  ASM_SMT_TAC[BEAL_WP_FRAME_REDUCE; BEAL_WP_POOL_FRAME; BEAL_WP_POOL_LITERAL]);;

type_invention_error := false;;
