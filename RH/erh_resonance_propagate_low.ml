(* ========================================================================= *)
(* Low digit propagation, for a general number field K. General version of   *)
(* RH/rh_resonance_propagate_low.ml (K = Q). The propagation induction of    *)
(* RH/rh_resonance_propagate_engine.ml is instantiated twice: tag            *)
(* propagation for full signals (the virtual spectral algebra product rule)  *)
(* and knowledge propagation for the residuals full minus alpha^i lead       *)
(* modulo a fixed precision (infimal convolution for knowledge, with the     *)
(* low residue copies of erh_view_with_lows).                                *)
(*                                                                           *)
(*   ERH_RESONANCE_LOW_TAG           Tag                                     *)
(*   ERH_RESONANCE_LOW_PEEL          Peel                                    *)
(*                                                                           *)
(* Encoding: as in RH/erh_resonance_propagate_low_spec.ml. The number field  *)
(* is kh:A ring in both theorems, and in ERH_RESONANCE_LOW_TAG the field     *)
(* k:K ring and the spectral algebra A:B ring of the tag tests are variables *)
(* of the statement: A, K and B are type variables, and the theorems hold    *)
(* for all A, K and B. The lemmas that do not depend on K are                *)
(* those of RH/rh_resonance_propagate_low.ml: RH_RESONANCE_LOW_THRESHOLD,    *)
(* _BAND_NE, _TRACKS_THIN, _TAGGED_COMBINE, _COORD_AXIS, _EREAL_LT,          *)
(* _BAND_TAGGED_IFF, _KNOWS_SUP, _KNOWS_PRODUCT, _LE_CENTER. Lemmas of this  *)
(* file: ERH_RESONANCE_LOW_OK, _R2, _EVAL_CONGR, _EVAL_OPS, _EVAL_ZERO,      *)
(* _EVAL_SND, _TAGGED_WALL, _TAGGING (the tagging propagator over            *)
(* O_K x O_K), _TAG, _RED, _RES_IN, _PEELING (the peeling propagator,        *)
(* stated for any reduction map red that is additive and multiplicative on   *)
(* O_K), _PEEL; ERH_RESONANCE_LOW_KNOWS_WALL (knowledge of what holds on a   *)
(* cell) stands in RH/rh_resonance_propagate_low.ml.                         *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 13 of the 14 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/erh_resonance_propagate_low_spec.ml";;
needs "RH/rh_resonance_propagate_low_band.ml";;
needs "RH/rh_resonance_propagate_engine.ml";;
needs "RH/rh_resonance_propagate_tagged.ml";;
needs "RH/erh_resonance_seed_rigid_support.ml";;
needs "RH/rh_resonance_derived.ml";;
needs "RH/rh_read_polytope.ml";;
needs "RH/rh_activation_transfer_spectral_algebra.ml";;
needs "RH/rh_resonance_propagate_low.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let ERH_RESONANCE_LOW_OK = prove
 (`!(kh:A ring).
        ring_0 kh IN ring_carrier(ring_of_integers kh) /\
        ring_1 kh IN ring_carrier(ring_of_integers kh) /\
        (!x. x IN ring_carrier(ring_of_integers kh) ==> x IN ring_carrier kh) /\
        (!x y. x IN ring_carrier(ring_of_integers kh) /\
               y IN ring_carrier(ring_of_integers kh)
               ==> ring_add kh x y IN ring_carrier(ring_of_integers kh) /\
                   ring_sub kh x y IN ring_carrier(ring_of_integers kh) /\
                   ring_mul kh x y IN ring_carrier(ring_of_integers kh)) /\
        (!x n. x IN ring_carrier(ring_of_integers kh)
               ==> ring_pow kh x n IN ring_carrier(ring_of_integers kh))`,
  ASM_SMT_TAC[RING_0; RING_OF_INTEGERS; RING_1; RING_OF_INTEGERS_SUBSET; RING_ADD;
    RING_SUB; RING_MUL; RING_POW]);;

let ERH_RESONANCE_LOW_R2 = prove
 (`!(kh:A ring).
   (!z. z IN ring_carrier
               (prod_ring (ring_of_integers kh) (ring_of_integers kh)) <=>
        FST z IN ring_carrier (ring_of_integers kh) /\
        SND z IN ring_carrier (ring_of_integers kh)) /\
   FST (ring_0 (prod_ring (ring_of_integers kh) (ring_of_integers kh))) =
   ring_0 kh /\
   SND (ring_0 (prod_ring (ring_of_integers kh) (ring_of_integers kh))) =
   ring_0 kh /\
   FST (ring_1 (prod_ring (ring_of_integers kh) (ring_of_integers kh))) =
   ring_1 kh /\
   SND (ring_1 (prod_ring (ring_of_integers kh) (ring_of_integers kh))) =
   ring_1 kh /\
   (!x y. FST (ring_sub (prod_ring (ring_of_integers kh) (ring_of_integers kh))
                 x y) = ring_sub kh (FST x) (FST y) /\
          SND (ring_sub (prod_ring (ring_of_integers kh) (ring_of_integers kh))
                 x y) = ring_sub kh (SND x) (SND y)) /\
   (!x y. FST (ring_add (prod_ring (ring_of_integers kh) (ring_of_integers kh))
                 x y) = ring_add kh (FST x) (FST y) /\
          SND (ring_add (prod_ring (ring_of_integers kh) (ring_of_integers kh))
                 x y) = ring_add kh (SND x) (SND y)) /\
   (!x y. FST (ring_mul (prod_ring (ring_of_integers kh) (ring_of_integers kh))
                 x y) = ring_mul kh (FST x) (FST y) /\
          SND (ring_mul (prod_ring (ring_of_integers kh) (ring_of_integers kh))
                 x y) = ring_mul kh (SND x) (SND y))`,
  ASM_SIMP_TAC[ring_sub; PROD_RING; RING_OF_INTEGERS; FORALL_PAIR_THM; IN_CROSS]);;

let ERH_RESONANCE_LOW_EVAL_CONGR = prove
 (`!(kh:A ring) (k:K ring) (A:B ring) alg Es red ph x y.
        erh_core_test kh k A alg Es red ph /\ (!e. e IN Es ==> x e = y e)
        ==> erh_core_test_eval red ph x = erh_core_test_eval red ph y`,
  MATCH_ACCEPT_TAC ERH_RESONANCE_EXTRACT_EVAL_CONGR);;

let ERH_RESONANCE_LOW_EVAL_OPS = prove
 (`!(kh:A ring) (k:K ring) (A:B ring) alg Es red ph (x:idx->A) y.
        ring_homomorphism (k,A) alg /\ erh_core_test kh k A alg Es red ph /\
        (!e. e IN Es ==> x e IN ring_carrier(ring_of_integers kh)) /\
        (!e. e IN Es ==> y e IN ring_carrier(ring_of_integers kh))
        ==> erh_core_test_eval red ph x IN ring_carrier A /\
            erh_core_test_eval red ph (\e. ring_mul kh (x e) (y e)) =
            ring_mul A (erh_core_test_eval red ph x)
                       (erh_core_test_eval red ph y) /\
            erh_core_test_eval red ph (\e. ring_sub kh (x e) (y e)) =
            ring_sub A (erh_core_test_eval red ph x)
                       (erh_core_test_eval red ph y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL ERH_CORE_TEST_EVAL_HOM) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "add") (ASSUME_TAC o CONJUNCT1))) THEN
  SUBGOAL_THEN
   `!e. e IN Es ==> ring_sub kh ((x:idx->A) e) (y e) IN
                    ring_carrier(ring_of_integers kh)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[ERH_RESONANCE_LOW_OK]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  REMOVE_THEN "add" (MP_TAC o BETA_RULE o
    SPECL [`\e. ring_sub kh ((x:idx->A) e) (y e)`; `y:idx->A`]) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `erh_core_test_eval (red:A->K) (ph:(idx->K)->B)
      (\e. ring_add kh (ring_sub kh ((x:idx->A) e) (y e)) (y e)) =
    erh_core_test_eval red ph x`
  SUBST1_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
      ERH_RESONANCE_LOW_EVAL_CONGR)) THEN
    ASM_SIMP_TAC[ERH_RESONANCE_LOW_OK; RING_RULE
     `!r a b:A. a IN ring_carrier r /\ b IN ring_carrier r
                ==> ring_add r (ring_sub r a b) b = a`];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[RING_RULE
   `!r a b:B. a IN ring_carrier r /\ b IN ring_carrier r
              ==> ring_sub r (ring_add r a b) b = a`]);;

let ERH_RESONANCE_LOW_EVAL_ZERO = prove
 (`!(kh:A ring) (k:K ring) (A:B ring) alg Es red ph.
        ring_homomorphism (k,A) alg /\ erh_core_test kh k A alg Es red ph
        ==> erh_core_test_eval red ph (\e:idx. ring_0 kh) = ring_0 A`,
  MATCH_ACCEPT_TAC ERH_RESONANCE_EXTRACT_EVAL_ZERO);;

let ERH_RESONANCE_LOW_EVAL_SND = prove
 (`!(kh:A ring) (k:K ring) (A:B ring) alg Es red ph (x:idx->A#A) (y:idx->A#A).
        ring_homomorphism (k,A) alg /\ erh_core_test kh k A alg Es red ph /\
        (!e. e IN Es ==> SND (x e) IN ring_carrier(ring_of_integers kh)) /\
        (!e. e IN Es ==> SND (y e) IN ring_carrier(ring_of_integers kh))
        ==> erh_core_test_eval red ph (\e. SND (x e)) IN ring_carrier A /\
            erh_core_test_eval red ph (\e. SND (y e)) IN ring_carrier A /\
            erh_core_test_eval red ph
              (\e. ring_mul kh (SND (x e)) (SND (y e))) =
            ring_mul A (erh_core_test_eval red ph (\e. SND (x e)))
                       (erh_core_test_eval red ph (\e. SND (y e))) /\
            erh_core_test_eval red ph
              (\e. ring_sub kh (SND (x e)) (SND (y e))) =
            ring_sub A (erh_core_test_eval red ph (\e. SND (x e)))
                       (erh_core_test_eval red ph (\e. SND (y e)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL [`kh:A ring`; `k:K ring`; `A:B ring`; `alg:K->B`;
                 `Es:idx->bool`; `red:A->K`; `ph:(idx->K)->B`;
                 `\e. SND ((x:idx->A#A) e)`; `\e. SND ((y:idx->A#A) e)`]
    ERH_RESONANCE_LOW_EVAL_OPS)) THEN
  MP_TAC(BETA_RULE(ISPECL [`kh:A ring`; `k:K ring`; `A:B ring`; `alg:K->B`;
                 `Es:idx->bool`; `red:A->K`; `ph:(idx->K)->B`;
                 `\e. SND ((y:idx->A#A) e)`; `\e. SND ((x:idx->A#A) e)`]
    ERH_RESONANCE_LOW_EVAL_OPS)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let ERH_RESONANCE_LOW_TAGGED_WALL = prove
 (`!(kh:A ring) Q q s (p:num#real) (V:(real^2)view) (k:K ring) (A:B ring)
    alg spec red ph l (J:I->bool) lows U (x:idx->A#A) i.
        number_field kh /\ rh_resonance_params q p /\
        rh_spectral_algebra k (rh_primes_scale_m s) A alg spec /\
        erh_tag_test kh Q s k A alg (rh_view_carrier V) red ph l /\
        erh_tag_test_good s k spec red ph l V J lows /\
        (!e. e IN rh_view_carrier V
             ==> SND (x e) IN ring_carrier(ring_of_integers kh)) /\
        rh_cell U /\ rh_view_holds_on (rh_view_center V) U x
        ==> rh_resonance_propagate_tagged spec i
              (erh_core_test_eval red ph (\e. SND (x e)))
              ((:real^2) DIFF rh_resonance_propagate_thin p U)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_resonance_propagate_tagged] THEN
  X_GEN_TAC `P:momentum` THEN
  ASM_CASES_TAC `P IN (spec:num->B->momentum->bool) i
                   (erh_core_test_eval (red:A->K) (ph:(idx->K)->B)
                      (\e. SND ((x:idx->A#A) e)))`
  THENL
   [MP_TAC(BETA_RULE(ISPECL [`kh:A ring`; `k:K ring`; `rh_primes_scale_m s`;
                   `A:B ring`; `alg:K->B`;
                   `spec:num->B->momentum->bool`;
                   `rh_view_carrier (V:(real^2)view)`;
                   `red:A->K`; `ph:(idx->K)->B`; `V:(real^2)view`;
                   `U:real^2->bool`; `\e. SND ((x:idx->A#A) e)`; `i:num`;
                   `P:momentum`] ERH_CORE_TEST_AVAILABLE_EVENTUALLY_SUPPORT_LE))
    THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[erh_tag_test];
        ASM_SMT_TAC[erh_tag_test_good];
        MATCH_MP_TAC RH_VIEW_HOLDS_ON_MAP THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
    X_GEN_TAC `y:real^2` THEN REWRITE_TAC[IN_DIFF; IN_UNIV;
      rh_resonance_propagate_thin; IN_ELIM_THM] THEN
    ASM_SMT_TAC[RH_RESONANCE_LOW_THRESHOLD];
    ASM_REWRITE_TAC[rh_spectral_algebra_pass; EVENTUALLY_TRUE]]);;

let ERH_RESONANCE_LOW_TAGGING = prove
 (`!(kh:A ring) Q q s (p:num#real) (V:(real^2)view) (k:K ring) (A:B ring)
    alg spec red ph l (J:I->bool) lows.
        number_field kh /\ rh_resonance_params q p /\
        rh_spectral_algebra k (rh_primes_scale_m s) A alg spec /\
        erh_tag_test kh Q s k A alg (rh_view_carrier V) red ph l /\
        erh_tag_test_good s k spec red ph l V J lows
        ==> rh_resonance_propagate_propagator p
              (rh_resonance_propagate_low_window p) V
              (prod_ring (ring_of_integers kh) (ring_of_integers kh))
              (\i x U. rh_resonance_propagate_tagged spec i
                         (erh_core_test_eval red ph (\e. SND (x e))) U)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism (k:K ring,A:B ring) alg /\
                erh_core_test (kh:A ring) k A alg
                  (rh_view_carrier (V:(real^2)view)) red ph`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[erh_tag_test; rh_spectral_algebra];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`kh:A ring`; `k:K ring`; `A:B ring`; `alg:K->B`;
                 `rh_view_carrier (V:(real^2)view)`; `red:A->K`;
                 `ph:(idx->K)->B`] ERH_RESONANCE_LOW_EVAL_SND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "snd") THEN
  MP_TAC(ISPECL [`kh:A ring`; `Q:(A)erh_digit_prime_data`; `q:num`;
                 `s:rh_scale`; `p:num#real`; `V:(real^2)view`; `k:K ring`;
                 `A:B ring`; `alg:K->B`; `spec:num->B->momentum->bool`;
                 `red:A->K`; `ph:(idx->K)->B`; `l:real`; `J:I->bool`;
                 `lows:I->(A)erh_low`] ERH_RESONANCE_LOW_TAGGED_WALL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "wall") THEN
  MP_TAC(SPEC_ALL RH_RESONANCE_PROPAGATE_LOW_WINDOW_VALID) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[rh_resonance_propagate_propagator; ERH_RESONANCE_LOW_R2] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT GEN_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`\e:idx. SND ((y:idx->A#A) e)`;
        `\e:idx. SND ((x:idx->A#A) e)`] o
      MATCH_MP (REWRITE_RULE[IMP_CONJ] ERH_RESONANCE_LOW_EVAL_CONGR)) THEN
    ASM_SIMP_TAC[];
    SMT_TAC[RH_RESONANCE_PROPAGATE_TAGGED_SUBSET];
    SMT_TAC[RH_RESONANCE_PROPAGATE_TAGGED_UNION];
    ASM_SIMP_TAC[ERH_RESONANCE_LOW_EVAL_ZERO; rh_resonance_propagate_tagged;
      RH_SPECTRAL_ALGEBRA_PASS_ZERO; EVENTUALLY_TRUE];
    ASM_SMT_TAC[RH_RESONANCE_LOW_TAGGED_COMBINE; RH_SPECTRAL_ALGEBRA_PASS_SUB];
    ASM_SMT_TAC[RH_RESONANCE_PROPAGATE_TAGGED_SUBSET];
    MAP_EVERY X_GEN_TAC [`A1:real^2->bool`; `B1:real^2->bool`; `K:real^2->bool`;
                         `x:idx->A#A`; `y:idx->A#A`; `i:num`; `h:num`] THEN
    STRIP_TAC THEN
    USE_THEN "snd" (MP_TAC o SPECL [`x:idx->A#A`; `y:idx->A#A`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN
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
    ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RH_RESONANCE_PROPAGATE_TRACKS_INTER THEN
      ASM_SIMP_TAC[RH_RESONANCE_PROPAGATE_WINDOW_TRACKS_BAND;
                   ARITH_RULE `0 < i + 1`; RH_RESONANCE_LOW_TRACKS_THIN];
      ASM_SMT_TAC[RH_RESONANCE_LOW_BAND_NE]];
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN
    USE_THEN "snd" (MP_TAC o SPECL [`z:idx->A#A`; `x:idx->A#A`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC (RATOR_CONV o RATOR_CONV o RAND_CONV)
      [ARITH_RULE `i = 0 + i`] THEN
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
     [REWRITE_TAC[rh_resonance_propagate_tagged] THEN GEN_TAC THEN
      ASM_SIMP_TAC[RH_SPECTRAL_ALGEBRA_PASS_BOT; EVENTUALLY_TRUE];
      ASM_SIMP_TAC[];
      REWRITE_TAC[rh_resonance_propagate_tagged; DIFF_EQ_EMPTY; NOT_IN_EMPTY;
                  EVENTUALLY_TRUE];
      ASM_SIMP_TAC[RH_RESONANCE_PROPAGATE_WINDOW_TRACKS_BAND];
      ASM_SMT_TAC[RH_RESONANCE_LOW_BAND_NE];
      ASM_SMT_TAC[RH_RESONANCE_PROPAGATE_WIDE_STEP]]]);;

let ERH_RESONANCE_LOW_TAG = prove
 (`!(kh:A ring) Q sa s (p:num#real) (V:(real^2)view) n setup
    (out:num->idx->A#A) (lows:num->(A)erh_low) (k:K ring) (A:B ring) alg
    spec red ph l (c0:A) i P.
        erh_digit_prime kh Q /\ rh_primes_scale (erh_digit_prime_q Q) sa s /\
        rh_resonance_params (erh_digit_prime_q Q) p /\
        rh_resonance_setup
          (prod_ring (ring_of_integers kh) (ring_of_integers kh)) p V n
          setup /\
        rh_resonance_pulse
          (prod_ring (ring_of_integers kh) (ring_of_integers kh)) p V n
          setup out /\
        rh_resonance_params_k p = rh_primes_scale_m s /\
        &(rh_primes_scale_m s) pow 100 <= rh_resonance_params_b p /\
        (!j. j < n ==> erh_low kh Q (rh_view_carrier V) (lows j)) /\
        (!j e. j < n /\ e IN rh_view_carrier V
               ==> erh_low_x (lows j) e =
                   rh_resonance_full (rh_resonance_setup_y setup) j e) /\
        (!j. j < n ==> erh_low_v (lows j) = &10 * &(rh_resonance_params_k p))
        /\
        (!j r. j < n /\
               r * &(rh_resonance_params_k p) IN
               rh_primes_band_carrier (rh_primes_scale_l s)
               ==> r IN rh_primes_band_carrier (erh_low_big_s (lows j))) /\
        rh_spectral_algebra k (rh_primes_scale_m s) A alg spec /\
        erh_tag_test kh Q s k A alg (rh_view_carrier V) red ph l /\
        erh_tag_test_good s k spec red ph l V {j | j < n} lows /\
        c0 IN ring_carrier(ring_of_integers kh) /\
        i < n /\ rh_momentum_s P = lib_ereal (&1)
        ==> rh_spectral_algebra_pass spec (rh_primes_scale_m s)
              (erh_core_test_eval red ph
                 (\e. ring_mul kh c0 (rh_resonance_full out i e))) P`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`kh:A ring`; `Q:(A)erh_digit_prime_data`;
                 `erh_digit_prime_q (Q:(A)erh_digit_prime_data)`;
                 `s:rh_scale`; `p:num#real`; `V:(real^2)view`;
                 `k:K ring`; `A:B ring`; `alg:K->B`;
                 `spec:num->B->momentum->bool`;
                 `red:A->K`; `ph:(idx->K)->B`; `l:real`; `{j:num | j < n}`;
                 `lows:num->(A)erh_low`] ERH_RESONANCE_LOW_TAGGING) THEN
  ASM_SIMP_TAC[ERH_DIGIT_PRIME_NUMBER_FIELD] THEN DISCH_THEN(LABEL_TAC "prop") THEN
  SUBGOAL_THEN `ring_homomorphism (k:K ring,A:B ring) alg /\
                erh_core_test (kh:A ring) k A alg
                  (rh_view_carrier (V:(real^2)view)) red ph /\
                l IN rh_primes_band_carrier (rh_primes_scale_core s)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[erh_tag_test; rh_spectral_algebra];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. f IN rh_resonance_propagate_window_trims p
               (rh_resonance_propagate_low_window p) 0
        ==> (l * f) * &(rh_resonance_params_k p) IN
            rh_primes_band_carrier (rh_primes_scale_l s)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RH_RESONANCE_PROPAGATE_LOW_WINDOW_LOW];
    ALL_TAC] THEN
  UNDISCH_THEN `rh_resonance_params_k p = rh_primes_scale_m s` (SUBST_ALL_TAC o SYM)
    THEN
  MP_TAC(ISPECL [`erh_digit_prime_q (Q:(A)erh_digit_prime_data)`;
    `prod_ring (ring_of_integers (kh:A ring)) (ring_of_integers kh)`;
    `p:num#real`; `V:(real^2)view`; `n:num`; `setup:(A#A)rh_resonance_setup`;
    `out:num->idx->A#A`] RH_RESONANCE_PULSE_DERIVED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  USE_THEN "prop" (MP_TAC o SPECL
   [`erh_digit_prime_q (Q:(A)erh_digit_prime_data)`; `n:num`;
    `setup:(A#A)rh_resonance_setup`; `rh_resonance_params_k p`;
    `3 * rh_resonance_params_k p`; `out:num->idx->A#A`] o
   MATCH_MP (ONCE_REWRITE_RULE
    [TAUT `a /\ b /\ c /\ d /\ e ==> f <=> d ==> a /\ b /\ c /\ e ==> f`]
    RH_RESONANCE_PROPAGATE_PROPAGATOR_PROPAGATE)) THEN
  ASM_SIMP_TAC[RH_RESONANCE_PROPAGATE_LOW_WINDOW_VALID; LE_REFL] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `a:num` THEN DISCH_TAC THEN
    SIMP_TAC[RH_RESONANCE_LOW_BAND_TAGGED_IFF; ARITH_RULE `0 < 1`;
             REAL_DIV_1] THEN
    X_GEN_TAC `P1:momentum` THEN
    DISCH_THEN(X_CHOOSE_THEN `f:real` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `erh_core_test_eval (red:A->K) (ph:(idx->K)->B)
        (\e. SND (rh_resonance_setup_y (setup:(A#A)rh_resonance_setup) a e)) =
      erh_core_test_eval red ph (erh_low_x ((lows:num->(A)erh_low) a))`
    SUBST1_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
        ERH_RESONANCE_LOW_EVAL_CONGR)) THEN
      ASM_SIMP_TAC[rh_resonance_full];
      ALL_TAC] THEN
    FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o REWRITE_RULE[IN_ELIM_THM] o
      GEN_REWRITE_RULE I [erh_tag_test_good]) THEN
    EXISTS_TAC `f:real` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[];
      ASM_SIMP_TAC[erh_low_dest; RH_MOMENTUM_COORD_SMUL;
                   RH_RESONANCE_LOW_COORD_AXIS;
                   lib_ereal_cmul; RH_RESONANCE_LOW_EREAL_LT] THEN
      MP_TAC(ISPECL [`erh_digit_prime_q (Q:(A)erh_digit_prime_data)`;
                     `p:num#real`; `f:real`]
             RH_RESONANCE_PROPAGATE_LOW_WINDOW_DEST) THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `i:num`) THEN
  ASM_SIMP_TAC[RH_RESONANCE_LOW_BAND_TAGGED_IFF; RH_RESONANCE_PARAMS_K_POS] THEN
  DISCH_THEN(MP_TAC o SPEC `P:momentum`) THEN ANTS_TAC THENL
   [ASM_SMT_TAC[RH_RESONANCE_PROPAGATE_LOW_WINDOW_OUT]; ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!e. e IN rh_view_carrier (V:(real^2)view)
        ==> SND ((out:num->idx->A#A) i e) IN
            ring_carrier(ring_of_integers (kh:A ring))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_RESONANCE_DERIVED_TYPED; ERH_RESONANCE_LOW_R2];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[rh_resonance_full; MATCH_MP
    (REWRITE_RULE[IMP_CONJ] ERH_CORE_TEST_EVAL_SMUL) th]) THEN
  MATCH_MP_TAC RH_SPECTRAL_ALGEBRA_PASS_SMUL THEN
  MAP_EVERY EXISTS_TAC [`k:K ring`; `rh_resonance_params_k p`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP ERH_CORE_TEST_RED o CONJUNCT1 o
      GEN_REWRITE_RULE I [erh_core_test]) THEN
    ASM_SIMP_TAC[];
    ASM_SMT_TAC[ERH_CORE_TEST_EVAL_HOM]]);;

let ERH_RESONANCE_LOW_RED = prove
 (`!(kh:A ring) Q N.
        erh_digit_prime kh Q
        ==> ~(erh_digit_prime_q Q EXP N = 0) /\
            FINITE (ring_carrier
                      (integer_mod_ring (erh_digit_prime_q Q EXP N))) /\
            (!x. x IN ring_carrier(ring_of_integers kh)
                 ==> erh_digit_prime_red Q N x IN
                     ring_carrier
                       (integer_mod_ring (erh_digit_prime_q Q EXP N))) /\
            erh_digit_prime_red Q N (ring_0 kh) =
            ring_0 (integer_mod_ring (erh_digit_prime_q Q EXP N)) /\
            (!x y. x IN ring_carrier(ring_of_integers kh) /\
                   y IN ring_carrier(ring_of_integers kh)
                   ==> erh_digit_prime_red Q N (ring_add kh x y) =
                       ring_add (integer_mod_ring (erh_digit_prime_q Q EXP N))
                         (erh_digit_prime_red Q N x)
                         (erh_digit_prime_red Q N y) /\
                       erh_digit_prime_red Q N (ring_sub kh x y) =
                       ring_sub (integer_mod_ring (erh_digit_prime_q Q EXP N))
                         (erh_digit_prime_red Q N x)
                         (erh_digit_prime_red Q N y) /\
                       erh_digit_prime_red Q N (ring_mul kh x y) =
                       ring_mul (integer_mod_ring (erh_digit_prime_q Q EXP N))
                         (erh_digit_prime_red Q N x)
                         (erh_digit_prime_red Q N y))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `N:num` o MATCH_MP ERH_DIGIT_PRIME_RED_HOM) THEN
  ASM_SIMP_TAC[FINITE_INTEGER_MOD_RING; EXP_EQ_0; ERH_DIGIT_PRIME_PRIME_Q;
    PRIME_IMP_NZ] THEN
  MAP_EVERY (fun th -> FIRST_ASSUM(ASSUME_TAC o
      REWRITE_RULE[RING_OF_INTEGERS] o MATCH_MP th))
   [RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_SUB; RING_HOMOMORPHISM_MUL;
    RING_HOMOMORPHISM_0] THEN
  ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
  SIMP_TAC[SUBSET; FORALL_IN_IMAGE]);;

let ERH_RESONANCE_LOW_RES_IN = prove
 (`!(kh:A ring) (r:int ring) (red:A->int) al i (z:A#A).
        (!x. x IN ring_carrier(ring_of_integers kh)
             ==> red x IN ring_carrier r) /\
        al IN ring_carrier(ring_of_integers kh) /\
        FST z IN ring_carrier(ring_of_integers kh) /\
        SND z IN ring_carrier(ring_of_integers kh)
        ==> ring_sub kh (SND z) (ring_mul kh (ring_pow kh al i) (FST z)) IN
            ring_carrier(ring_of_integers kh) /\
            red (ring_sub kh (SND z) (ring_mul kh (ring_pow kh al i) (FST z)))
            IN ring_carrier r`,
  ASM_SMT_TAC[ERH_RESONANCE_LOW_OK]);;

let ERH_RESONANCE_LOW_PEELING = prove
 (`!(kh:A ring) q N (red:A->int) (al:A) (p:num#real) (V:(real^2)view)
    (W:(real^2)view).
        ~(q EXP N = 0) /\ rh_resonance_params q p /\ rh_view_le V W /\
        rh_view_carrier W = rh_view_carrier V /\
        al IN ring_carrier(ring_of_integers kh) /\
        (!x. x IN ring_carrier(ring_of_integers kh)
             ==> red x IN ring_carrier(integer_mod_ring(q EXP N))) /\
        red (ring_0 kh) = ring_0 (integer_mod_ring(q EXP N)) /\
        (!x y. x IN ring_carrier(ring_of_integers kh) /\
               y IN ring_carrier(ring_of_integers kh)
               ==> red (ring_add kh x y) =
                   ring_add (integer_mod_ring(q EXP N)) (red x) (red y) /\
                   red (ring_sub kh x y) =
                   ring_sub (integer_mod_ring(q EXP N)) (red x) (red y) /\
                   red (ring_mul kh x y) =
                   ring_mul (integer_mod_ring(q EXP N)) (red x) (red y))
        ==> rh_resonance_propagate_propagator p
              (rh_resonance_propagate_low_window p) V
              (prod_ring (ring_of_integers kh) (ring_of_integers kh))
              (\i x U. rh_view_knows W q
                         (ring_additive_group (integer_mod_ring (q EXP N)))
                         (\e. red (ring_sub kh (SND (x e))
                                     (ring_mul kh (ring_pow kh al i)
                                        (FST (x e)))))
                         (\P:real^2. if P IN U then &1 else &0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_RESONANCE_LOW_THRESHOLD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`kh:A ring`; `integer_mod_ring (q EXP N)`; `red:A->int`;
                 `al:A`] ERH_RESONANCE_LOW_RES_IN) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  MP_TAC(GEN `i:num` (BETA_RULE(ISPECL
   [`\z:A#A. (red:A->int) (ring_sub kh (SND z)
                (ring_mul kh (ring_pow kh al i) (FST z)))`;
    `V:(real^2)view`; `W:(real^2)view`; `q:num`;
    `ring_additive_group (integer_mod_ring (q EXP N))`]
   ERH_RESONANCE_LOW_KNOWS_WALL))) THEN
  ASM_REWRITE_TAC[ABELIAN_RING_ADDITIVE_GROUP; RING_ADDITIVE_GROUP] THEN
  DISCH_THEN(LABEL_TAC "wall") THEN
  REWRITE_TAC[rh_resonance_propagate_propagator; ERH_RESONANCE_LOW_R2] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RH_VIEW_KNOWS_CONGR];
    ASM_SMT_TAC[RH_VIEW_KNOWS_WEAKEN];
    MAP_EVERY X_GEN_TAC [`i:num`; `x:idx->A#A`; `U:real^2->bool`;
                         `W1:real^2->bool`] THEN
    STRIP_TAC THEN MATCH_MP_TAC RH_VIEW_KNOWS_WEAKEN THEN
    EXISTS_TAC `\P:real^2. max ((\P:real^2. if P IN (U:real^2->bool) then &1
                                            else &0) P)
                               ((\P:real^2. if P IN (W1:real^2->bool) then &1
                                            else &0) P)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RH_RESONANCE_LOW_KNOWS_SUP THEN ASM_REWRITE_TAC[];
      ASM_SMT_TAC[]];
    REPEAT GEN_TAC THEN MATCH_MP_TAC RH_VIEW_KNOWS_CONGR THEN
    EXISTS_TAC
     `\e:idx. group_id (ring_additive_group (integer_mod_ring (q EXP N)))` THEN
    ASM_SIMP_TAC[RH_VIEW_KNOWS_ZERO; ABELIAN_RING_ADDITIVE_GROUP; RING_ADDITIVE_GROUP;
      ERH_RESONANCE_LOW_OK; RING_MUL_RZERO; RING_SUB_REFL];
    REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC RH_VIEW_KNOWS_CONGR THEN
    EXISTS_TAC
     `\e. group_div (ring_additive_group (integer_mod_ring (q EXP N)))
            ((red:A->int) (ring_sub kh (SND ((x:idx->A#A) e))
                             (ring_mul kh (ring_pow kh al i) (FST (x e)))))
            (red (ring_sub kh (SND ((y:idx->A#A) e))
                    (ring_mul kh (ring_pow kh al i) (FST (y e)))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RH_VIEW_KNOWS_SUB THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[group_div; RING_ADDITIVE_GROUP; GSYM ring_sub] THEN
    X_GEN_TAC `e:idx` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `FST ((x:idx->A#A) e) IN ring_carrier(ring_of_integers kh) /\
      SND (x e) IN ring_carrier(ring_of_integers kh) /\
      FST ((y:idx->A#A) e) IN ring_carrier(ring_of_integers kh) /\
      SND (y e) IN ring_carrier(ring_of_integers kh)`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[ERH_RESONANCE_LOW_OK; RING_RULE
     `!r sx sy P fx fy:A.
        sx IN ring_carrier r /\ sy IN ring_carrier r /\
        P IN ring_carrier r /\ fx IN ring_carrier r /\ fy IN ring_carrier r
        ==> ring_sub r (ring_sub r sx sy) (ring_mul r P (ring_sub r fx fy)) =
            ring_sub r (ring_sub r sx (ring_mul r P fx))
                       (ring_sub r sy (ring_mul r P fy))`];
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN MATCH_MP_TAC RH_VIEW_KNOWS_WEAKEN THEN
    EXISTS_TAC `(rh_pl_fun (rh_cell_support K))` THEN
    ASM_SIMP_TAC[RH_RESONANCE_PROPAGATE_INDICATOR_WALL];
    MAP_EVERY X_GEN_TAC [`Ac:real^2->bool`; `Bc:real^2->bool`; `K:real^2->bool`;
                         `x:idx->A#A`; `y:idx->A#A`; `i:num`; `h:num`] THEN
    STRIP_TAC THEN MATCH_MP_TAC RH_VIEW_KNOWS_CONGR THEN
    EXISTS_TAC
     `\e. group_mul (ring_additive_group (integer_mod_ring (q EXP N)))
            (ring_mul (integer_mod_ring (q EXP N))
               ((red:A->int) (SND ((x:idx->A#A) e)))
               (red (ring_sub kh (SND ((y:idx->A#A) e))
                       (ring_mul kh (ring_pow kh al i) (FST (y e))))))
            (ring_mul (integer_mod_ring (q EXP N))
               (red (ring_mul kh (ring_pow kh al i) (FST (y e))))
               (red (ring_sub kh (SND (x e))
                       (ring_mul kh (ring_pow kh al 1) (FST (x e))))))` THEN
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
                     RH_VIEW_HOLDS_ON_MAP; ERH_RESONANCE_LOW_OK; RING_MUL];
        REPEAT STRIP_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPECL [`Y:real^2`; `X:real^2`])
        THEN ONCE_REWRITE_TAC[VECTOR_ADD_SYM] THEN
        ASM_SIMP_TAC[rh_resonance_propagate_thin; IN_ELIM_THM]];
      ALL_TAC] THEN
    REWRITE_TAC[RING_ADDITIVE_GROUP] THEN
    X_GEN_TAC `e:idx` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `FST ((x:idx->A#A) e) IN ring_carrier(ring_of_integers kh) /\
      SND (x e) IN ring_carrier(ring_of_integers kh) /\
      FST ((y:idx->A#A) e) IN ring_carrier(ring_of_integers kh) /\
      SND (y e) IN ring_carrier(ring_of_integers kh)`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[ERH_RESONANCE_LOW_OK; RING_POW_ADD; RING_RULE
     `!r sx sy P a fx fy:A.
        sx IN ring_carrier r /\ sy IN ring_carrier r /\
        P IN ring_carrier r /\ a IN ring_carrier r /\
        fx IN ring_carrier r /\ fy IN ring_carrier r
        ==> ring_sub r (ring_mul r sx sy)
              (ring_mul r (ring_mul r P a) (ring_mul r fx fy)) =
            ring_add r
              (ring_mul r sx (ring_sub r sy (ring_mul r P fy)))
              (ring_mul r (ring_mul r P fy) (ring_sub r sx (ring_mul r a fx)))`];
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN MATCH_MP_TAC RH_VIEW_KNOWS_CONGR THEN
    EXISTS_TAC
     `\e. ring_mul (integer_mod_ring (q EXP N))
            ((red:A->int) (SND ((z:idx->A#A) e)))
            (red (ring_sub kh (SND ((x:idx->A#A) e))
                    (ring_mul kh (ring_pow kh al i) (FST (x e)))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RH_RESONANCE_LOW_KNOWS_PRODUCT THEN ASM_REWRITE_TAC[] THEN
      MAP_EVERY EXISTS_TAC
       [`p:num#real`; `(rh_pl_fun (rh_cell_support K))`; `\P:real^2. &0`;
        `rh_resonance_propagate_window_band p
           (rh_resonance_propagate_low_window p) i h`] THEN
      ASM_SIMP_TAC[RH_CELL_SUPPORT_NONNEG_APPLY; REAL_LE_REFL] THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC ERH_RESONANCE_LOW_KNOWS_WALL THEN
        EXISTS_TAC `V:(real^2)view` THEN
        ASM_SIMP_TAC[ABELIAN_RING_ADDITIVE_GROUP; RING_ADDITIVE_GROUP;
                     RH_VIEW_HOLDS_ON_MAP];
        ASM_SMT_TAC[RH_VIEW_KNOWS_AT_ZERO; ABELIAN_RING_ADDITIVE_GROUP;
          RING_ADDITIVE_GROUP];
        REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_RESONANCE_PROPAGATE_WIDE_STEP THEN
        MAP_EVERY EXISTS_TAC [`q:num`; `K:real^2->bool`; `X:real^2`] THEN
        ASM_REWRITE_TAC[rh_resonance_propagate_thin; IN_ELIM_THM]];
      ALL_TAC] THEN
    X_GEN_TAC `e:idx` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `FST ((z:idx->A#A) e) IN ring_carrier(ring_of_integers kh) /\
      SND (z e) IN ring_carrier(ring_of_integers kh) /\
      FST ((x:idx->A#A) e) IN ring_carrier(ring_of_integers kh) /\
      SND (x e) IN ring_carrier(ring_of_integers kh) /\
      FST (z e) = SND (z e)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[ERH_RESONANCE_LOW_R2];
      ALL_TAC] THEN
    ASM_SIMP_TAC[ERH_RESONANCE_LOW_OK; RING_RULE
     `!r s P f c:A.
        s IN ring_carrier r /\ P IN ring_carrier r /\
        f IN ring_carrier r /\ c IN ring_carrier r
        ==> ring_sub r (ring_mul r c s) (ring_mul r P (ring_mul r c f)) =
            ring_mul r c (ring_sub r s (ring_mul r P f))`]]);;

let ERH_RESONANCE_LOW_PEEL = prove
 (`!(kh:A ring) Q (p:num#real) (V:(real^2)view) n setup
    (out:num->idx->A#A) (lows:num->(A)erh_low) (c0:A) j N i.
        erh_digit_prime kh Q /\
        rh_resonance_params (erh_digit_prime_q Q) p /\
        rh_resonance_setup
          (prod_ring (ring_of_integers kh) (ring_of_integers kh)) p V n
          setup /\
        rh_resonance_pulse
          (prod_ring (ring_of_integers kh) (ring_of_integers kh)) p V n
          setup out /\
        (!m. m < n ==> erh_low kh Q (rh_view_carrier V) (lows m)) /\
        (!m. m < n ==> erh_low_v (lows m) = &10 * &(rh_resonance_params_k p))
        /\
        (!m. m < n
             ==> ?f:int->A.
                   !e. e IN rh_view_carrier V
                       ==> f (erh_low_res Q (lows m) e) =
                           ring_sub kh
                             (rh_resonance_full (rh_resonance_setup_y setup) m e)
                             (ring_mul kh (erh_digit_prime_alpha Q)
                                (rh_resonance_lead (rh_resonance_setup_y setup)
                                   m e))) /\
        c0 IN ring_carrier(ring_of_integers kh) /\
        ring_mul kh c0
          (ring_pow kh (erh_digit_prime_alpha Q) (rh_resonance_params_k p)) =
        erh_digit_prime_beta Q j /\
        i < n
        ==> rh_view_knows (erh_view_with_lows Q V {m | m < n} lows)
              (erh_digit_prime_q Q)
              (ring_additive_group
                 (integer_mod_ring (erh_digit_prime_q Q EXP N)))
              (\e. erh_digit_prime_red Q N
                     (ring_sub kh (ring_mul kh c0 (rh_resonance_full out i e))
                        (ring_mul kh (erh_digit_prime_beta Q j)
                           (rh_resonance_lead out i e))))
              (\P:real^2. max (P$1) (&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `W = erh_view_with_lows (Q:(A)erh_digit_prime_data)
                    (V:(real^2)view) {m:num | m < n} lows` THEN
  SUBGOAL_THEN `rh_view_le (V:(real^2)view) W /\
                rh_view_carrier W = rh_view_carrier V`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ERH_VIEW_LE_WITH_LOWS; ERH_VIEW_REL_WITH_LOWS; FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL ERH_RESONANCE_LOW_RED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `erh_digit_prime_alpha (Q:(A)erh_digit_prime_data) IN
                ring_carrier(ring_of_integers kh)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[erh_digit_prime_alpha; ERH_DIGIT_PRIME_BETA_IN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a e. a < n /\ e IN rh_view_carrier (V:(real^2)view)
          ==> FST (rh_resonance_setup_y (setup:(A#A)rh_resonance_setup) a e) IN
              ring_carrier(ring_of_integers kh) /\
              SND (rh_resonance_setup_y setup a e) IN
              ring_carrier(ring_of_integers kh)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_resonance_setup; ERH_RESONANCE_LOW_R2];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`erh_digit_prime_q (Q:(A)erh_digit_prime_data)`;
    `prod_ring (ring_of_integers (kh:A ring)) (ring_of_integers kh)`;
    `p:num#real`; `V:(real^2)view`; `n:num`; `setup:(A#A)rh_resonance_setup`;
    `out:num->idx->A#A`] RH_RESONANCE_PULSE_DERIVED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!e. e IN rh_view_carrier (V:(real^2)view)
        ==> FST ((out:num->idx->A#A) i e) IN
            ring_carrier(ring_of_integers (kh:A ring)) /\
            SND (out i e) IN ring_carrier(ring_of_integers kh)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_RESONANCE_DERIVED_TYPED; ERH_RESONANCE_LOW_R2];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`kh:A ring`; `erh_digit_prime_q (Q:(A)erh_digit_prime_data)`;
                 `N:num`; `erh_digit_prime_red (Q:(A)erh_digit_prime_data) N`;
                 `erh_digit_prime_alpha (Q:(A)erh_digit_prime_data)`;
                 `p:num#real`; `V:(real^2)view`; `W:(real^2)view`]
         ERH_RESONANCE_LOW_PEELING) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`erh_digit_prime_q (Q:(A)erh_digit_prime_data)`; `n:num`;
    `setup:(A#A)rh_resonance_setup`; `rh_resonance_params_k p`;
    `3 * rh_resonance_params_k p`; `out:num->idx->A#A`] o
   MATCH_MP (ONCE_REWRITE_RULE
    [TAUT `a /\ b /\ c /\ d /\ e ==> f <=> d ==> a /\ b /\ c /\ e ==> f`]
    RH_RESONANCE_PROPAGATE_PROPAGATOR_PROPAGATE)) THEN
  ASM_SIMP_TAC[RH_RESONANCE_PROPAGATE_LOW_WINDOW_VALID; LE_REFL] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `a:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `a:num` o check (fun th ->
      can (find_term (fun t -> is_const t &&
                               fst(dest_const t) = "erh_low_res")) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `f:int->A`) THEN
    MATCH_MP_TAC RH_VIEW_KNOWS_WEAKEN THEN
    EXISTS_TAC `\P:real^2. max (erh_low_dest ((lows:num->(A)erh_low) a) dot P)
                               (&0)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RH_VIEW_KNOWS_OF_HOLDS_SINGLE THEN
      REWRITE_TAC[ABELIAN_RING_ADDITIVE_GROUP; RING_ADDITIVE_GROUP] THEN
      CONJ_TAC THENL [ASM_SMT_TAC[ERH_RESONANCE_LOW_RES_IN]; ALL_TAC] THEN
      MATCH_MP_TAC RH_VIEW_HOLDS_CONGR THEN
      EXISTS_TAC `\e. erh_digit_prime_red (Q:(A)erh_digit_prime_data) N
                        ((f:int->A)
                           (erh_low_res Q ((lows:num->(A)erh_low) a) e))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RH_VIEW_HOLDS_MONO THEN EXISTS_TAC `W:(real^2)view` THEN
        REWRITE_TAC[RH_RESONANCE_LOW_LE_CENTER] THEN
        MATCH_MP_TAC RH_VIEW_HOLDS_MAP THEN MATCH_MP_TAC RH_VIEW_HOLDS_MAP THEN
        REWRITE_TAC[ETA_AX] THEN
        MATCH_MP_TAC RH_VIEW_HAS_HOLDS THEN EXPAND_TAC "W" THEN
        ASM_SIMP_TAC[ERH_VIEW_HAS_WITH_LOWS; FINITE_NUMSEG_LT; IN_ELIM_THM];
        ASM_SIMP_TAC[RH_VIEW_REL_CENTER; RING_POW_1; ERH_RESONANCE_LOW_OK;
          rh_resonance_full; rh_resonance_lead]];
      ALL_TAC] THEN
    X_GEN_TAC `P:real^2` THEN REWRITE_TAC[] THEN COND_CASES_TAC THENL
     [ALL_TAC; REAL_ARITH_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `&1 <= x ==> &1 <= max x (&0)`) THEN
    ASM_SIMP_TAC[erh_low_dest; DOT_LMUL] THEN
    REWRITE_TAC[rh_axis; DOT_2; VECTOR_2; REAL_MUL_LID; REAL_MUL_LZERO;
                REAL_ADD_RID] THEN
    UNDISCH_TAC `P IN rh_resonance_propagate_window_band p
                   (rh_resonance_propagate_low_window p) 1 0` THEN
    REWRITE_TAC[rh_resonance_propagate_window_band; IN_ELIM_THM; REAL_DIV_1] THEN
    ASM_SMT_TAC[RH_RESONANCE_PROPAGATE_LOW_WINDOW_DEST];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC RH_VIEW_KNOWS_WEAKEN_HOMOGENEOUS THEN
  EXISTS_TAC `\P:real^2. if P IN rh_resonance_propagate_window_band p
                                  (rh_resonance_propagate_low_window p)
                                  (rh_resonance_params_k p)
                                  (3 * rh_resonance_params_k p)
                         then &1 else &0` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_VIEW_KNOWS_CONGR THEN
    EXISTS_TAC
     `\e. ring_mul (integer_mod_ring
                     (erh_digit_prime_q (Q:(A)erh_digit_prime_data) EXP N))
            (erh_digit_prime_red Q N c0)
            (erh_digit_prime_red Q N
               (ring_sub kh (SND ((out:num->idx->A#A) i e))
                  (ring_mul kh
                     (ring_pow kh (erh_digit_prime_alpha Q)
                        (rh_resonance_params_k p))
                     (FST (out i e)))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RH_VIEW_KNOWS_CONST_MUL THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `e:idx` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `FST ((out:num->idx->A#A) i e) IN ring_carrier(ring_of_integers kh) /\
      SND (out i e) IN ring_carrier(ring_of_integers kh) /\
      ring_pow kh (erh_digit_prime_alpha (Q:(A)erh_digit_prime_data))
        (rh_resonance_params_k p) IN ring_carrier(ring_of_integers kh)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[ERH_RESONANCE_LOW_OK]; ALL_TAC] THEN
    REWRITE_TAC[rh_resonance_full; rh_resonance_lead] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq (concl th) &&
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "erh_digit_prime_beta")) (concl th))) THEN
    ASM_SIMP_TAC[ERH_RESONANCE_LOW_OK; RING_RULE
     `!r c s P f:A.
        c IN ring_carrier r /\ s IN ring_carrier r /\
        P IN ring_carrier r /\ f IN ring_carrier r
        ==> ring_sub r (ring_mul r c s) (ring_mul r (ring_mul r c P) f) =
            ring_mul r c (ring_sub r s (ring_mul r P f))`];
    ALL_TAC] THEN
  X_GEN_TAC `P:real^2` THEN REWRITE_TAC[] THEN
  ASM_CASES_TAC `(P:real^2)$1 <= &0` THENL
   [DISJ1_TAC THEN ASM_REAL_ARITH_TAC; DISJ2_TAC] THEN
  EXISTS_TAC `inv((P:real^2)$1)` THEN
  ASM_SIMP_TAC[REAL_LT_INV_EQ] THEN
  SUBGOAL_THEN `max ((P:real^2)$1) (&0) = P$1` SUBST1_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[rh_resonance_propagate_window_band; IN_ELIM_THM;
              VECTOR_MUL_COMPONENT] THEN
  ASM_SMT_TAC[REAL_MUL_LINV; RH_RESONANCE_PROPAGATE_LOW_WINDOW_OUT]);;
