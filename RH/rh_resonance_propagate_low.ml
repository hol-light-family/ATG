(* ========================================================================= *)
(* Low digit propagation. The propagation induction of                       *)
(* RH/rh_resonance_propagate_engine.ml is instantiated twice: tag            *)
(* propagation for full signals (the virtual spectral algebra product rule)  *)
(* and knowledge propagation for the residuals full minus alpha^i lead       *)
(* modulo a fixed precision (infimal convolution for knowledge, with the low *)
(* residue copies of rh_view_with_lows).                                     *)
(*                                                                           *)
(*   RH_RESONANCE_LOW_TAG            Tag                                     *)
(*   RH_RESONANCE_LOW_PEEL           Peel                                    *)
(*                                                                           *)
(* Encoding: as in RH/rh_resonance_propagate_low_spec.ml. In                 *)
(* RH_RESONANCE_LOW_TAG the field k:K ring and the spectral algebra A:B ring *)
(* of the tag tests are variables of the statement: K and B are type         *)
(* variables, and the theorem holds for all K and B. The tagging propagator  *)
(* and the peeling propagator are RH_RESONANCE_LOW_TAGGING and               *)
(* RH_RESONANCE_LOW_PEELING.                                                 *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 19 of the 20 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_resonance_propagate_low_spec.ml";;
needs "RH/rh_resonance_propagate_low_band.ml";;
needs "RH/rh_resonance_propagate_engine.ml";;
needs "RH/rh_resonance_propagate_tagged.ml";;
needs "RH/rh_resonance_seed_rigid_support.ml";;
needs "RH/rh_resonance_derived.ml";;
needs "RH/rh_read_polytope.ml";;
needs "RH/rh_activation_transfer_spectral_algebra.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_RESONANCE_LOW_THRESHOLD = prove
 (`!q p. rh_resonance_params q p ==> &1 <= rh_resonance_params_b p pow 4`,
  REPEAT STRIP_TAC THEN RH_RESONANCE_PULSE_BOUND_TAC `q:num` `p:num#real` THEN
  MATCH_MP_TAC REAL_POW_LE_1 THEN ASM_REAL_ARITH_TAC);;

let RH_RESONANCE_LOW_BAND_NE = prove
 (`!q p w i h.
        rh_resonance_params q p /\ rh_resonance_propagate_window q p w /\ 0 < i
        ==> ~(vec 0 IN rh_resonance_propagate_window_band p w i h)`,
  REWRITE_TAC[rh_resonance_propagate_window; rh_resonance_propagate_window_band;
              rh_resonance_propagate_window_trims; IN_ELIM_THM; IN_REAL_INTERVAL;
              VEC_COMPONENT; real_div; REAL_MUL_LZERO] THEN
  ASM_SMT_TAC[RH_RESONANCE_PARAMS_ETA_POS; RH_RESONANCE_PARAMS_B_POS; REAL_LE_MUL; REAL_LE_INV;
    REAL_POW_LE]);;

let RH_RESONANCE_LOW_TRACKS_THIN = prove
 (`!p (U:real^2->bool).
        rh_cell U
        ==> rh_resonance_propagate_tracks (rh_resonance_propagate_thin p U)
              (\P. !u. u IN rh_cell_vertices U
                       ==> lib_ereal_le (rh_momentum_coord P u)
                                        (lib_ereal (rh_resonance_params_b p pow 4)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_RESONANCE_PROPAGATE_TRACKS_OF_STABLE THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_MOMENTUM_STABLE_BALL THEN
    ASM_SMT_TAC[RH_CELL_FINITE_VERTICES; RH_MOMENTUM_STABLE_OBS_COORD; rh_momentum_stable_obs];
    ASM_SIMP_TAC[rh_resonance_propagate_thin; IN_ELIM_THM; RH_MOMENTUM_OF_COORD; lib_ereal_le;
      RH_CELL_SUPPORT_APPLY_LEMMA; REAL_SUP_LE_FINITE; FINITE_IMAGE; RH_CELL_FINITE_VERTICES;
      IMAGE_EQ_EMPTY; RH_CELL_VERTICES_NONEMPTY; FORALL_IN_IMAGE]]);;

let RH_RESONANCE_LOW_R2 = prove
 (`ring_carrier (prod_ring integer_ring integer_ring) = (:int#int) /\
   FST (ring_0 (prod_ring integer_ring integer_ring)) = &0 /\
   SND (ring_0 (prod_ring integer_ring integer_ring)) = &0 /\
   (!x y. FST (ring_sub (prod_ring integer_ring integer_ring) x y) =
          FST x - FST y /\
          SND (ring_sub (prod_ring integer_ring integer_ring) x y) =
          SND x - SND y) /\
   (!x y. FST (ring_add (prod_ring integer_ring integer_ring) x y) =
          FST x + FST y /\
          SND (ring_add (prod_ring integer_ring integer_ring) x y) =
          SND x + SND y) /\
   (!x y. FST (ring_mul (prod_ring integer_ring integer_ring) x y) =
          FST x * FST y /\
          SND (ring_mul (prod_ring integer_ring integer_ring) x y) =
          SND x * SND y)`,
  ASM_SIMP_TAC[ring_sub; PROD_RING; INTEGER_RING; FORALL_PAIR_THM; CROSS_UNIV; INT_SUB]);;

let RH_RESONANCE_LOW_EVAL_CONGR = prove
 (`!(k:K ring) (A:B ring) alg Es red ph x y.
        rh_core_test k A alg Es red ph /\ (!e. e IN Es ==> x e = y e)
        ==> rh_core_test_eval red ph x = rh_core_test_eval red ph y`,
  MATCH_ACCEPT_TAC RH_RESONANCE_EXTRACT_EVAL_CONGR);;

let RH_RESONANCE_LOW_TAGGED_WALL = prove
 (`!q s (p:num#real) (V:(real^2)view) (k:K ring) (A:B ring) alg spec red ph l
    (J:I->bool) lows U (x:idx->int#int) i.
        rh_resonance_params q p /\
        rh_spectral_algebra k (rh_primes_scale_m s) A alg spec /\
        rh_tag_test q s k A alg (rh_view_carrier V) red ph l /\
        rh_tag_test_good s k spec red ph l V J lows /\
        rh_cell U /\ rh_view_holds_on (rh_view_center V) U x
        ==> rh_resonance_propagate_tagged spec i
              (rh_core_test_eval red ph (\e. SND (x e)))
              ((:real^2) DIFF rh_resonance_propagate_thin p U)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_resonance_propagate_tagged] THEN
  X_GEN_TAC `P:momentum` THEN
  ASM_CASES_TAC `P IN (spec:num->B->momentum->bool) i
                   (rh_core_test_eval (red:int->K) (ph:(idx->K)->B)
                      (\e. SND ((x:idx->int#int) e)))`
  THENL
   [MP_TAC(ISPECL [`k:K ring`; `rh_primes_scale_m s`; `A:B ring`; `alg:K->B`;
                   `spec:num->B->momentum->bool`; `rh_view_carrier (V:(real^2)view)`;
                   `red:int->K`; `ph:(idx->K)->B`; `V:(real^2)view`;
                   `U:real^2->bool`; `\e. SND ((x:idx->int#int) e)`; `i:num`;
                   `P:momentum`] RH_CORE_TEST_AVAILABLE_EVENTUALLY_SUPPORT_LE) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[rh_tag_test; rh_tag_test_good; RH_VIEW_HOLDS_ON_MAP];
      ALL_TAC] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
    REWRITE_TAC[rh_resonance_propagate_thin] THEN
    ASM_SMT_TAC[RH_RESONANCE_LOW_THRESHOLD];
    ASM_REWRITE_TAC[rh_spectral_algebra_pass; EVENTUALLY_TRUE]]);;

let RH_RESONANCE_LOW_TAGGED_COMBINE = prove
 (`!(spec:num->B->momentum->bool) i a b c U.
        rh_resonance_propagate_tagged spec i a U /\
        rh_resonance_propagate_tagged spec i b U /\
        (!P. rh_spectral_algebra_pass spec i a P /\
             rh_spectral_algebra_pass spec i b P
             ==> rh_spectral_algebra_pass spec i c P)
        ==> rh_resonance_propagate_tagged spec i c U`,
  ASM_SMT_TAC[rh_resonance_propagate_tagged; EVENTUALLY_MONO]);;

let RH_RESONANCE_LOW_TAGGING = prove
 (`!q s (p:num#real) (V:(real^2)view) (k:K ring) (A:B ring) alg spec red ph l
    (J:I->bool) lows.
        rh_resonance_params q p /\
        rh_spectral_algebra k (rh_primes_scale_m s) A alg spec /\
        rh_tag_test q s k A alg (rh_view_carrier V) red ph l /\
        rh_tag_test_good s k spec red ph l V J lows
        ==> rh_resonance_propagate_propagator p
              (rh_resonance_propagate_low_window p) V
              (prod_ring integer_ring integer_ring)
              (\i x U. rh_resonance_propagate_tagged spec i
                         (rh_core_test_eval red ph (\e. SND (x e))) U)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism (k:K ring,A:B ring) alg /\
                rh_core_test k A alg (rh_view_carrier (V:(real^2)view)) red ph`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_tag_test; rh_spectral_algebra];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `A:B ring`; `alg:K->B`; `rh_view_carrier (V:(real^2)view)`;
                 `red:int->K`; `ph:(idx->K)->B`] RH_CORE_TEST_EVAL_HOM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_RESONANCE_PROPAGATE_LOW_WINDOW_VALID) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[rh_resonance_propagate_propagator; RH_RESONANCE_LOW_R2] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT GEN_TAC THEN
    MP_TAC(ISPECL [`k:K ring`; `A:B ring`; `alg:K->B`; `rh_view_carrier (V:(real^2)view)`;
                   `red:int->K`; `ph:(idx->K)->B`; `\e:idx. SND ((y:idx->int#int) e)`;
                   `\e:idx. SND ((x:idx->int#int) e)`] RH_RESONANCE_LOW_EVAL_CONGR) THEN
    ASM_SIMP_TAC[];
    MESON_TAC[RH_RESONANCE_PROPAGATE_TAGGED_SUBSET];
    MESON_TAC[RH_RESONANCE_PROPAGATE_TAGGED_UNION];
    ASM_SIMP_TAC[RH_CORE_TEST_EVAL_CONST] THEN
    SUBGOAL_THEN `(red:int->K) (&0) = ring_0 k` SUBST1_TAC THENL
     [MP_TAC(ISPECL [`integer_ring`; `k:K ring`; `red:int->K`]
        RING_HOMOMORPHISM_0) THEN
      ASM_SMT_TAC[INTEGER_RING; rh_core_test];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:K ring`; `A:B ring`; `alg:K->B`] RING_HOMOMORPHISM_0) THEN
    ASM_SIMP_TAC[rh_resonance_propagate_tagged; RH_SPECTRAL_ALGEBRA_PASS_ZERO; EVENTUALLY_TRUE];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RH_RESONANCE_LOW_EVAL_SUB] THEN
    ASM_MESON_TAC[RH_RESONANCE_LOW_TAGGED_COMBINE; RH_SPECTRAL_ALGEBRA_PASS_SUB];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_RESONANCE_PROPAGATE_TAGGED_SUBSET THEN
    EXISTS_TAC `(:real^2) DIFF rh_resonance_propagate_thin p K` THEN
    CONJ_TAC THENL [ALL_TAC; SET_TAC[]] THEN
    ASM_SIMP_TAC[RH_RESONANCE_LOW_TAGGED_WALL];
    MAP_EVERY X_GEN_TAC [`A1:real^2->bool`; `B1:real^2->bool`; `K:real^2->bool`;
                         `x:idx->int#int`; `y:idx->int#int`; `i:num`; `h:num`] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[ARITH_RULE `i + 1 = 1 + i`] THEN
    MATCH_MP_TAC RH_RESONANCE_PROPAGATE_TAGGED_MUL THEN
    MAP_EVERY EXISTS_TAC
     [`k:K ring`; `rh_primes_scale_m s`; `alg:K->B`;
      `rh_resonance_propagate_window_band p (rh_resonance_propagate_low_window p) 1 h`;
      `rh_resonance_propagate_window_band p (rh_resonance_propagate_low_window p) i h`;
      `rh_resonance_propagate_thin p A1`; `rh_resonance_propagate_thin p B1`;
      `\P. (?s. rh_momentum_s P = lib_ereal s /\
               s / &(1 + i) IN
               rh_resonance_propagate_window_trims p
                 (rh_resonance_propagate_low_window p) (1 + h)) /\
           (!u. u IN rh_cell_vertices K
                ==> lib_ereal_le (rh_momentum_coord P u)
                                 (lib_ereal (rh_resonance_params_b p pow 4)))`] THEN
    ONCE_REWRITE_TAC[ARITH_RULE `1 + h = h + 1`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RH_RESONANCE_LOW_TAGGED_WALL];
      ASM_SIMP_TAC[RH_RESONANCE_LOW_TAGGED_WALL];
      MATCH_MP_TAC RH_RESONANCE_PROPAGATE_TRACKS_INTER THEN
      ASM_SIMP_TAC[RH_RESONANCE_PROPAGATE_WINDOW_TRACKS_BAND; ARITH_RULE `0 < i + 1`;
                   RH_RESONANCE_LOW_TRACKS_THIN];
      ASM_SIMP_TAC[IN_INTER; RH_RESONANCE_LOW_BAND_NE; ARITH_RULE `0 < i + 1`]];
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC (RATOR_CONV o RATOR_CONV o RAND_CONV) [ARITH_RULE `i = 0 + i`] THEN
    MATCH_MP_TAC RH_RESONANCE_PROPAGATE_TAGGED_MUL THEN
    MAP_EVERY EXISTS_TAC
     [`k:K ring`; `rh_primes_scale_m s`; `alg:K->B`; `(:real^2)`;
      `rh_resonance_propagate_window_band p (rh_resonance_propagate_low_window p) i h`;
      `rh_resonance_propagate_thin p K`; `(:real^2)`;
      `\P. ?s. rh_momentum_s P = lib_ereal s /\
               s / &i IN
               rh_resonance_propagate_window_trims p
                 (rh_resonance_propagate_low_window p) (h + 1)`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[rh_resonance_propagate_tagged] THEN
      MP_TAC(ISPECL [`k:K ring`; `rh_primes_scale_m s`; `A:B ring`; `alg:K->B`;
                     `spec:num->B->momentum->bool`] RH_SPECTRAL_ALGEBRA_PASS_BOT) THEN
      ASM_SIMP_TAC[EVENTUALLY_TRUE];
      ASM_SIMP_TAC[RH_RESONANCE_LOW_TAGGED_WALL];
      REWRITE_TAC[rh_resonance_propagate_tagged; DIFF_EQ_EMPTY; NOT_IN_EMPTY;
                  EVENTUALLY_TRUE];
      ASM_SIMP_TAC[RH_RESONANCE_PROPAGATE_WINDOW_TRACKS_BAND];
      ASM_SMT_TAC[RH_RESONANCE_LOW_BAND_NE];
      ASM_SIMP_TAC[IN_UNIV; RH_RESONANCE_PROPAGATE_WIDE_STEP]]]);;

let RH_RESONANCE_LOW_COORD_AXIS = prove
 (`!P. rh_momentum_coord P rh_axis = rh_momentum_s P`,
  GEN_TAC THEN REWRITE_TAC[rh_momentum_s; rh_axis] THEN AP_TERM_TAC THEN
  SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; BASIS_COMPONENT; VECTOR_2; ARITH]);;

let RH_RESONANCE_LOW_EREAL_LT = prove
 (`!a b. lib_ereal_lt (lib_ereal a) (lib_ereal b) <=> a < b`,
  REWRITE_TAC[lib_ereal_lt; lib_ereal_le; injectivity "lib_ereal"] THEN
  REAL_ARITH_TAC);;

let RH_RESONANCE_LOW_BAND_TAGGED_IFF = prove
 (`!(spec:num->B->momentum->bool) j x p w i h.
        0 < i
        ==> (rh_resonance_propagate_tagged spec j x
               (rh_resonance_propagate_window_band p w i h) <=>
             !P. (?s. rh_momentum_s P = lib_ereal s /\
                      s / &i IN rh_resonance_propagate_window_trims p w h)
                 ==> rh_spectral_algebra_pass spec j x P)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_RESONANCE_PROPAGATE_TRACKS_TAGGED_IFF THEN
  ASM_SIMP_TAC[RH_RESONANCE_PROPAGATE_WINDOW_TRACKS_BAND]);;

let RH_RESONANCE_LOW_TAG = prove
 (`!q sa s (p:num#real) (V:(real^2)view) n setup (out:num->idx->int#int)
    (lows:num->rh_low) (k:K ring) (A:B ring) alg spec red ph l
    (c0:int) i P.
        rh_digit_prime q /\ rh_primes_scale q sa s /\
        rh_resonance_params q p /\
        rh_resonance_setup (prod_ring integer_ring integer_ring) p V n setup /\
        rh_resonance_pulse (prod_ring integer_ring integer_ring) p V n setup
          out /\
        rh_resonance_params_k p = rh_primes_scale_m s /\
        &(rh_primes_scale_m s) pow 100 <= rh_resonance_params_b p /\
        (!j. j < n ==> rh_low q (rh_view_carrier V) (lows j)) /\
        (!j e. j < n /\ e IN rh_view_carrier V
               ==> rh_low_x (lows j) e =
                   rh_resonance_full (rh_resonance_setup_y setup) j e) /\
        (!j. j < n ==> rh_low_v (lows j) = &10 * &(rh_resonance_params_k p)) /\
        (!j r. j < n /\
               r * &(rh_resonance_params_k p) IN
               rh_primes_band_carrier (rh_primes_scale_l s)
               ==> r IN rh_primes_band_carrier (rh_low_big_s (lows j))) /\
        rh_spectral_algebra k (rh_primes_scale_m s) A alg spec /\
        rh_tag_test q s k A alg (rh_view_carrier V) red ph l /\
        rh_tag_test_good s k spec red ph l V {j | j < n} lows /\
        i < n /\ rh_momentum_s P = lib_ereal (&1)
        ==> rh_spectral_algebra_pass spec (rh_primes_scale_m s)
              (rh_core_test_eval red ph
                 (\e. c0 * rh_resonance_full out i e)) P`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`q:num`; `s:rh_scale`; `p:num#real`; `V:(real^2)view`;
                 `k:K ring`; `A:B ring`; `alg:K->B`; `spec:num->B->momentum->bool`;
                 `red:int->K`; `ph:(idx->K)->B`; `l:real`; `{j:num | j < n}`;
                 `lows:num->rh_low`] RH_RESONANCE_LOW_TAGGING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "prop") THEN
  SUBGOAL_THEN `ring_homomorphism (k:K ring,A:B ring) alg /\
                rh_core_test k A alg (rh_view_carrier (V:(real^2)view)) red ph /\
                l IN rh_primes_band_carrier (rh_primes_scale_core s)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_tag_test; rh_spectral_algebra];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. f IN rh_resonance_propagate_window_trims p
               (rh_resonance_propagate_low_window p) 0
        ==> (l * f) * &(rh_resonance_params_k p) IN
            rh_primes_band_carrier (rh_primes_scale_l s)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RH_RESONANCE_PROPAGATE_LOW_WINDOW_LOW];
    ALL_TAC] THEN
  UNDISCH_THEN `rh_resonance_params_k p = rh_primes_scale_m s` (SUBST_ALL_TAC o SYM) THEN
  USE_THEN "prop" (MP_TAC o SPECL [`q:num`; `n:num`;
    `setup:(int#int)rh_resonance_setup`; `rh_resonance_params_k p`;
    `3 * rh_resonance_params_k p`; `out:num->idx->int#int`] o
   MATCH_MP (ONCE_REWRITE_RULE
    [TAUT `a /\ b /\ c /\ d /\ e ==> f <=> d ==> a /\ b /\ c /\ e ==> f`]
    RH_RESONANCE_PROPAGATE_PROPAGATOR_PROPAGATE)) THEN
  ASM_SIMP_TAC[RH_RESONANCE_PROPAGATE_LOW_WINDOW_VALID; LE_REFL] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[RH_RESONANCE_PULSE_DERIVED];
      ALL_TAC] THEN
    X_GEN_TAC `a:num` THEN DISCH_TAC THEN
    SIMP_TAC[RH_RESONANCE_LOW_BAND_TAGGED_IFF; ARITH_RULE `0 < 1`;
             REAL_DIV_1] THEN
    X_GEN_TAC `Q:momentum` THEN
    DISCH_THEN(X_CHOOSE_THEN `f:real` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `rh_core_test_eval (red:int->K) (ph:(idx->K)->B)
        (\e. SND (rh_resonance_setup_y (setup:(int#int)rh_resonance_setup) a e)) =
      rh_core_test_eval red ph (rh_low_x ((lows:num->rh_low) a))`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[RH_RESONANCE_LOW_EVAL_CONGR; rh_resonance_full];
      ALL_TAC] THEN
    FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o REWRITE_RULE[IN_ELIM_THM] o
      GEN_REWRITE_RULE I [rh_tag_test_good]) THEN
    EXISTS_TAC `f:real` THEN CONJ_TAC THENL
     [ASM_SMT_TAC[];
      ASM_SIMP_TAC[rh_low_dest; RH_MOMENTUM_COORD_SMUL; RH_RESONANCE_LOW_COORD_AXIS;
                   lib_ereal_cmul; RH_RESONANCE_LOW_EREAL_LT] THEN
      MP_TAC(SPEC_ALL RH_RESONANCE_PROPAGATE_LOW_WINDOW_DEST) THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `i:num`) THEN ASM_SIMP_TAC[RH_RESONANCE_LOW_BAND_TAGGED_IFF;
    RH_RESONANCE_PARAMS_K_POS] THEN
  DISCH_THEN(MP_TAC o SPEC `P:momentum`) THEN ANTS_TAC THENL
   [ASM_SMT_TAC[RH_RESONANCE_PROPAGATE_LOW_WINDOW_OUT];
    ALL_TAC] THEN
  DISCH_TAC THEN
  ASM_SIMP_TAC[RH_CORE_TEST_EVAL_SMUL] THEN
  MATCH_MP_TAC RH_SPECTRAL_ALGEBRA_PASS_SMUL THEN
  MAP_EVERY EXISTS_TAC [`k:K ring`; `rh_resonance_params_k p`] THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP RH_CORE_TEST_RED o CONJUNCT1 o
      GEN_REWRITE_RULE I [rh_core_test]) THEN
    SIMP_TAC[];
    ASM_SIMP_TAC[RH_CORE_TEST_EVAL_HOM; rh_resonance_full]]);;

let RH_RESONANCE_LOW_RED = prove
 (`!q N. rh_digit_prime q
         ==> ~(q EXP N = 0) /\
             FINITE (ring_carrier (integer_mod_ring (q EXP N))) /\
             (!x. rh_digit_prime_red q N x IN ring_carrier (integer_mod_ring (q EXP N))) /\
             rh_digit_prime_red q N (&0) = ring_0 (integer_mod_ring (q EXP N)) /\
             rh_digit_prime_red q N (&1) = ring_1 (integer_mod_ring (q EXP N)) /\
             (!x y. rh_digit_prime_red q N (x + y) =
                    ring_add (integer_mod_ring (q EXP N))
                      (rh_digit_prime_red q N x) (rh_digit_prime_red q N y)) /\
             (!x y. rh_digit_prime_red q N (x - y) =
                    ring_sub (integer_mod_ring (q EXP N))
                      (rh_digit_prime_red q N x) (rh_digit_prime_red q N y)) /\
             (!x y. rh_digit_prime_red q N (x * y) =
                    ring_mul (integer_mod_ring (q EXP N))
                      (rh_digit_prime_red q N x) (rh_digit_prime_red q N y))`,
  ASM_SIMP_TAC[rh_digit_prime; EXP_EQ_0; PRIME_IMP_NZ; FINITE_INTEGER_MOD_RING; INTEGER_RING;
    IN_UNIV; ring_homomorphism; SUBSET; FORALL_IN_IMAGE; INT_SUB; ring_sub]);;

let RH_RESONANCE_LOW_KNOWS_SUP = prove
 (`!(W:(real^2)view) q N (x:idx->int) f g.
        rh_view_knows W q (ring_additive_group (integer_mod_ring (q EXP N))) x f /\
        rh_view_knows W q (ring_additive_group (integer_mod_ring (q EXP N))) x g
        ==> rh_view_knows W q (ring_additive_group (integer_mod_ring (q EXP N))) x
              (\P. max (f P) (g P))`,
  ASM_SMT_TAC[RH_VIEW_KNOWS_SUP; RING_ADDITIVE_GROUP_INTEGER_MOD_RING; ISOMORPHIC_GROUP_REFL]);;

let RH_RESONANCE_LOW_KNOWS_PRODUCT = prove
 (`!(W:(real^2)view) q N p (x:idx->int) y fa fb (U:real^2->bool) S.
        rh_resonance_params q p /\ ~(q EXP N = 0) /\
        (!P. &0 <= fa P) /\ (!P. &0 <= fb P) /\
        rh_view_knows W q (ring_additive_group (integer_mod_ring (q EXP N))) x fa /\
        rh_view_knows W q (ring_additive_group (integer_mod_ring (q EXP N))) y fb /\
        rh_view_knows W q (ring_additive_group (integer_mod_ring (q EXP N))) y
          (\P. if P IN S then &1 else &0) /\
        (!X Y. X + Y IN U /\ fa X <= rh_resonance_params_b p pow 4 /\
               fb Y <= rh_resonance_params_b p pow 4 ==> Y IN S)
        ==> rh_view_knows W q (ring_additive_group (integer_mod_ring (q EXP N)))
              (\e. ring_mul (integer_mod_ring (q EXP N)) (x e) (y e))
              (\P. if P IN U then &1 else &0)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_VIEW_KNOWS_MUL THEN
  MAP_EVERY EXISTS_TAC
   [`fa:real^2->real`;
    `\P:real^2. max (if P IN S then &1 else &0) ((fb:real^2->real) P)`] THEN
  ASM_REWRITE_TAC[FINITE_INTEGER_MOD_RING] THEN CONJ_TAC THENL
   [MATCH_MP_TAC RH_RESONANCE_LOW_KNOWS_SUP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_RESONANCE_LOW_THRESHOLD]);;

(* ------------------------------------------------------------------------- *)
(* What holds on a cell K over the view V is known at the support function   *)
(* of K over every view above V, after any map g into an abelian group.      *)
(* ------------------------------------------------------------------------- *)

let ERH_RESONANCE_LOW_KNOWS_WALL = prove
 (`!(g:C->D) (V:(real^2)view) W q (G:D group) K (x:idx->C).
        rh_view_le V W /\ abelian_group G /\ rh_cell K /\
        (!e. e IN rh_view_carrier V ==> g (x e) IN group_carrier G) /\
        rh_view_holds_on (rh_view_center V) K x
        ==> rh_view_knows W q G (\e. g (x e)) (rh_pl_fun (rh_cell_support K))`,
  ASM_SMT_TAC[RH_VIEW_KNOWS_MONO; RH_VIEW_HOLDS_ON_KNOWS; RH_VIEW_HOLDS_ON_MAP]);;

let RH_RESONANCE_LOW_PEELING = prove
 (`!q (p:num#real) (V:(real^2)view) (W:(real^2)view) N.
        rh_digit_prime q /\ rh_resonance_params q p /\ rh_view_le V W /\
        rh_view_carrier W = rh_view_carrier V
        ==> rh_resonance_propagate_propagator p
              (rh_resonance_propagate_low_window p) V
              (prod_ring integer_ring integer_ring)
              (\i x U. rh_view_knows (W:(real^2)view) q (ring_additive_group (integer_mod_ring (q EXP N))) (\e. (rh_digit_prime_red q N (SND (x e) - rh_digit_prime_alpha q pow i * FST (x e)))) (\P:real^2. if P IN U then &1 else &0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o CONJUNCT1 o SPEC `N:num` o
              MATCH_MP RH_RESONANCE_LOW_RED) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o SPEC `N:num` o
              MATCH_MP RH_RESONANCE_LOW_RED) THEN
  MP_TAC(SPEC_ALL RH_RESONANCE_LOW_THRESHOLD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(GEN `i:num` (BETA_RULE(ISPECL
   [`\z:int#int. rh_digit_prime_red q N
                   (SND z - rh_digit_prime_alpha q pow i * FST z)`;
    `V:(real^2)view`; `W:(real^2)view`; `q:num`;
    `ring_additive_group (integer_mod_ring (q EXP N))`]
   ERH_RESONANCE_LOW_KNOWS_WALL))) THEN
  ASM_REWRITE_TAC[ABELIAN_RING_ADDITIVE_GROUP; RING_ADDITIVE_GROUP] THEN
  DISCH_THEN(LABEL_TAC "wall") THEN
  REWRITE_TAC[rh_resonance_propagate_propagator; RH_RESONANCE_LOW_R2] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RH_VIEW_KNOWS_CONGR];
    ASM_SMT_TAC[RH_VIEW_KNOWS_WEAKEN];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_VIEW_KNOWS_WEAKEN THEN
    EXISTS_TAC `\P:real^2. max ((\P:real^2. if P IN (U:real^2->bool) then &1 else &0) P) ((\P:real^2. if P IN (W':real^2->bool) then &1 else &0) P)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC RH_RESONANCE_LOW_KNOWS_SUP THEN ASM_REWRITE_TAC[];
      ASM_SMT_TAC[]];
    REPEAT GEN_TAC THEN MATCH_MP_TAC RH_VIEW_KNOWS_CONGR THEN
    EXISTS_TAC `\e:idx. group_id (ring_additive_group (integer_mod_ring (q EXP N)))` THEN CONJ_TAC THENL
     [MATCH_MP_TAC RH_VIEW_KNOWS_ZERO THEN REWRITE_TAC[ABELIAN_RING_ADDITIVE_GROUP];
      ASM_SMT_TAC[RING_ADDITIVE_GROUP; RH_RESONANCE_LOW_RED]];
    REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC RH_VIEW_KNOWS_CONGR THEN
    EXISTS_TAC `\e. group_div (ring_additive_group (integer_mod_ring (q EXP N))) (rh_digit_prime_red q N (SND ((x:idx->int#int) e) - rh_digit_prime_alpha q pow i * FST ((x:idx->int#int) e))) (rh_digit_prime_red q N (SND ((y:idx->int#int) e) - rh_digit_prime_alpha q pow i * FST ((y:idx->int#int) e)))` THEN CONJ_TAC THENL
     [MATCH_MP_TAC RH_VIEW_KNOWS_SUB THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[group_div; RING_ADDITIVE_GROUP; GSYM ring_sub] THEN
      ASM_SMT_TAC[RH_RESONANCE_LOW_RED]];
    REPEAT GEN_TAC THEN
    ASM_SMT_TAC[RH_VIEW_KNOWS_WEAKEN; RH_RESONANCE_PROPAGATE_INDICATOR_WALL];
    MAP_EVERY X_GEN_TAC [`Ac:real^2->bool`; `Bc:real^2->bool`; `K:real^2->bool`;
                         `x:idx->int#int`; `y:idx->int#int`; `i:num`; `h:num`] THEN
    STRIP_TAC THEN MATCH_MP_TAC RH_VIEW_KNOWS_CONGR THEN
    EXISTS_TAC
     `\e. group_mul (ring_additive_group (integer_mod_ring (q EXP N)))
            (ring_mul (integer_mod_ring (q EXP N)) (rh_digit_prime_red q N (SND ((x:idx->int#int) e)))
                             (rh_digit_prime_red q N (SND ((y:idx->int#int) e) - rh_digit_prime_alpha q pow i * FST ((y:idx->int#int) e))))
            (ring_mul (integer_mod_ring (q EXP N))
               (rh_digit_prime_red q N (rh_digit_prime_alpha q pow i *
                                        FST ((y:idx->int#int) e)))
               (rh_digit_prime_red q N (SND ((x:idx->int#int) e) - rh_digit_prime_alpha q pow 1 * FST ((x:idx->int#int) e))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RH_VIEW_KNOWS_ADD THEN CONJ_TAC THEN
      MATCH_MP_TAC RH_RESONANCE_LOW_KNOWS_PRODUCT THEN ASM_REWRITE_TAC[] THENL
       [MAP_EVERY EXISTS_TAC
         [`p:num#real`; `(rh_pl_fun (rh_cell_support Ac))`;
          `(rh_pl_fun (rh_cell_support Bc))`;
          `rh_resonance_propagate_window_band p
             (rh_resonance_propagate_low_window p) i h`];
        MAP_EVERY EXISTS_TAC
         [`p:num#real`; `(rh_pl_fun (rh_cell_support Bc))`;
          `(rh_pl_fun (rh_cell_support Ac))`;
          `rh_resonance_propagate_window_band p
             (rh_resonance_propagate_low_window p) 1 h`]] THEN
      ASM_SIMP_TAC[RH_CELL_SUPPORT_NONNEG_APPLY] THEN CONJ_TAC THENL
       [MATCH_MP_TAC ERH_RESONANCE_LOW_KNOWS_WALL THEN
        EXISTS_TAC `V:(real^2)view` THEN
        ASM_SIMP_TAC[ABELIAN_RING_ADDITIVE_GROUP; RING_ADDITIVE_GROUP;
                     RH_VIEW_HOLDS_ON_MAP];
        ASM_SIMP_TAC[rh_resonance_propagate_thin; IN_ELIM_THM];
        MATCH_MP_TAC ERH_RESONANCE_LOW_KNOWS_WALL THEN
        EXISTS_TAC `V:(real^2)view` THEN
        ASM_SIMP_TAC[ABELIAN_RING_ADDITIVE_GROUP; RING_ADDITIVE_GROUP;
                     RH_VIEW_HOLDS_ON_MAP];
        REPEAT STRIP_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPECL [`Y:real^2`; `X:real^2`])
        THEN ONCE_REWRITE_TAC[VECTOR_ADD_SYM] THEN
        ASM_SIMP_TAC[rh_resonance_propagate_thin; IN_ELIM_THM]];
      REWRITE_TAC[RING_ADDITIVE_GROUP] THEN
      ASM_SMT_TAC[RH_RESONANCE_LOW_RED; INT_POW_ADD]];
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN MATCH_MP_TAC RH_VIEW_KNOWS_CONGR THEN
    EXISTS_TAC
     `\e. ring_mul (integer_mod_ring (q EXP N)) (rh_digit_prime_red q N (SND ((z:idx->int#int) e)))
                         (rh_digit_prime_red q N (SND ((x:idx->int#int) e) - rh_digit_prime_alpha q pow i * FST ((x:idx->int#int) e)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RH_RESONANCE_LOW_KNOWS_PRODUCT THEN ASM_REWRITE_TAC[] THEN
      MAP_EVERY EXISTS_TAC [`p:num#real`; `(rh_pl_fun (rh_cell_support K))`; `\P:real^2. &0`;
                            `rh_resonance_propagate_window_band p (rh_resonance_propagate_low_window p) i h`] THEN
      ASM_SIMP_TAC[RH_CELL_SUPPORT_NONNEG_APPLY; REAL_LE_REFL] THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC RH_VIEW_KNOWS_MONO THEN EXISTS_TAC `V:(real^2)view` THEN
      ASM_SIMP_TAC[RH_VIEW_HOLDS_ON_KNOWS; ABELIAN_RING_ADDITIVE_GROUP; RING_ADDITIVE_GROUP;
        RH_VIEW_HOLDS_ON_MAP];
        ASM_SIMP_TAC[RH_VIEW_KNOWS_AT_ZERO; ABELIAN_RING_ADDITIVE_GROUP; RING_ADDITIVE_GROUP];
        REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_RESONANCE_PROPAGATE_WIDE_STEP THEN
        MAP_EVERY EXISTS_TAC [`q:num`; `K:real^2->bool`; `X:real^2`] THEN
        ASM_REWRITE_TAC[rh_resonance_propagate_thin; IN_ELIM_THM]];
      ASM_SMT_TAC[RH_RESONANCE_LOW_RED; PROD_RING]]]);;

let RH_RESONANCE_LOW_LE_CENTER = prove
 (`!V:(real^2)view. rh_view_le V (rh_view_center V)`,
  REWRITE_TAC[rh_view_center; RH_VIEW_LE_SUP]);;

let RH_RESONANCE_LOW_PEEL = prove
 (`!q (p:num#real) (V:(real^2)view) n setup (out:num->idx->int#int)
    (lows:num->rh_low) (c0:int) j N i.
        rh_digit_prime q /\ rh_resonance_params q p /\
        rh_resonance_setup (prod_ring integer_ring integer_ring) p V n setup /\
        rh_resonance_pulse (prod_ring integer_ring integer_ring) p V n setup
          out /\
        (!m. m < n ==> rh_low q (rh_view_carrier V) (lows m)) /\
        (!m. m < n ==> rh_low_v (lows m) = &10 * &(rh_resonance_params_k p)) /\
        (!m. m < n
             ==> ?f:int->int.
                   !e. e IN rh_view_carrier V
                       ==> f (rh_low_res q (lows m) e) =
                           rh_resonance_full (rh_resonance_setup_y setup) m e -
                           rh_digit_prime_alpha q *
                           rh_resonance_lead (rh_resonance_setup_y setup) m e) /\
        c0 * rh_digit_prime_alpha q pow (rh_resonance_params_k p) =
        rh_digit_prime_beta q j /\
        i < n
        ==> rh_view_knows (rh_view_with_lows q V {m | m < n} lows) q
              (ring_additive_group (integer_mod_ring (q EXP N)))
              (\e. rh_digit_prime_red q N
                     (c0 * rh_resonance_full out i e -
                      rh_digit_prime_beta q j * rh_resonance_lead out i e))
              (\P:real^2. max (P$1) (&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `W = rh_view_with_lows q (V:(real^2)view) {m:num | m < n} lows` THEN
  SUBGOAL_THEN `rh_view_le (V:(real^2)view) W /\
                rh_view_carrier W = rh_view_carrier V`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_VIEW_LE_WITH_LOWS; RH_VIEW_REL_WITH_LOWS; FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o CONJUNCT1 o SPEC `N:num` o
              MATCH_MP RH_RESONANCE_LOW_RED) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o SPEC `N:num` o
              MATCH_MP RH_RESONANCE_LOW_RED) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o SPEC `N:num` o
              MATCH_MP RH_RESONANCE_LOW_RED) THEN
  MP_TAC(SPEC_ALL RH_RESONANCE_LOW_PEELING) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`q:num`; `n:num`; `setup:(int#int)rh_resonance_setup`;
    `rh_resonance_params_k p`; `3 * rh_resonance_params_k p`; `out:num->idx->int#int`] o
   MATCH_MP (ONCE_REWRITE_RULE
    [TAUT `a /\ b /\ c /\ d /\ e ==> f <=> d ==> a /\ b /\ c /\ e ==> f`]
    RH_RESONANCE_PROPAGATE_PROPAGATOR_PROPAGATE)) THEN
  ASM_SIMP_TAC[RH_RESONANCE_PROPAGATE_LOW_WINDOW_VALID; LE_REFL] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[RH_RESONANCE_PULSE_DERIVED];
      ALL_TAC] THEN
    X_GEN_TAC `a:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `a:num` o check (can (find_term ((=) `rh_low_res`)) o concl)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `f:int->int`) THEN
    MATCH_MP_TAC RH_VIEW_KNOWS_WEAKEN THEN
    EXISTS_TAC `\P:real^2. max (rh_low_dest ((lows:num->rh_low) a) dot P) (&0)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RH_VIEW_KNOWS_OF_HOLDS_SINGLE THEN
      ASM_REWRITE_TAC[ABELIAN_RING_ADDITIVE_GROUP; RING_ADDITIVE_GROUP] THEN
      MATCH_MP_TAC RH_VIEW_HOLDS_CONGR THEN
      EXISTS_TAC `\e. rh_digit_prime_red q N
                        ((f:int->int) (rh_low_res q ((lows:num->rh_low) a) e))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RH_VIEW_HOLDS_MONO THEN EXISTS_TAC `W:(real^2)view` THEN
        REWRITE_TAC[RH_RESONANCE_LOW_LE_CENTER] THEN
        MATCH_MP_TAC RH_VIEW_HOLDS_MAP THEN MATCH_MP_TAC RH_VIEW_HOLDS_MAP THEN
        REWRITE_TAC[ETA_AX] THEN
        MATCH_MP_TAC RH_VIEW_HAS_HOLDS THEN EXPAND_TAC "W" THEN
        ASM_SIMP_TAC[RH_VIEW_HAS_WITH_LOWS; FINITE_NUMSEG_LT; IN_ELIM_THM];
        ASM_SIMP_TAC[RH_VIEW_REL_CENTER; INT_POW_1; rh_resonance_full; rh_resonance_lead]];
      ALL_TAC] THEN
    X_GEN_TAC `P:real^2` THEN REWRITE_TAC[] THEN COND_CASES_TAC THENL
     [ALL_TAC; REAL_ARITH_TAC] THEN
    ASM_SIMP_TAC[rh_low_dest; DOT_LMUL] THEN
    REWRITE_TAC[rh_axis; DOT_2; VECTOR_2; REAL_MUL_LID; REAL_MUL_LZERO;
                REAL_ADD_RID] THEN
    UNDISCH_TAC `P IN rh_resonance_propagate_window_band p
                   (rh_resonance_propagate_low_window p) 1 0` THEN
    REWRITE_TAC[rh_resonance_propagate_window_band; IN_ELIM_THM; REAL_DIV_1] THEN
    ASM_SMT_TAC[RH_RESONANCE_PROPAGATE_LOW_WINDOW_DEST];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL RH_RESONANCE_LOW_RED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC RH_VIEW_KNOWS_WEAKEN_HOMOGENEOUS THEN
  EXISTS_TAC `\P:real^2. if P IN rh_resonance_propagate_window_band p
                                  (rh_resonance_propagate_low_window p)
                                  (rh_resonance_params_k p)
                                  (3 * rh_resonance_params_k p)
                         then &1 else &0` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_VIEW_KNOWS_CONGR THEN
    EXISTS_TAC
     `\e. ring_mul (integer_mod_ring (q EXP N)) (rh_digit_prime_red q N c0)
            (rh_digit_prime_red q N
               (SND ((out:num->idx->int#int) i e) -
                rh_digit_prime_alpha q pow (rh_resonance_params_k p) *
                FST (out i e)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RH_VIEW_KNOWS_CONST_MUL THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[GSYM(ASSUME `!x y. rh_digit_prime_red q N (x * y) = ring_mul (integer_mod_ring (q
        EXP N)) (rh_digit_prime_red q N x) (rh_digit_prime_red q N y)`); rh_resonance_full;
        rh_resonance_lead] THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `P:real^2` THEN REWRITE_TAC[] THEN
  ASM_CASES_TAC `(P:real^2)$1 <= &0` THENL
   [DISJ1_TAC THEN ASM_REAL_ARITH_TAC; DISJ2_TAC] THEN
  EXISTS_TAC `inv((P:real^2)$1)` THEN
  SUBGOAL_THEN `&0 < (P:real^2)$1` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LT_INV_EQ] THEN
  SUBGOAL_THEN `max ((P:real^2)$1) (&0) = P$1` SUBST1_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_MUL_LINV; REAL_LT_IMP_NZ; rh_resonance_propagate_window_band; IN_ELIM_THM;
    VECTOR_MUL_COMPONENT] THEN
  ASM_SMT_TAC[RH_RESONANCE_PROPAGATE_LOW_WINDOW_OUT]);;
