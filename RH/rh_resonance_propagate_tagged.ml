(* ========================================================================= *)
(* Tags on regions of the plane. rh_resonance_propagate_tagged spec i x U    *)
(* says that x passes tag i at every momentum where U occurs frequently      *)
(* along rigid approximation; rh_resonance_propagate_tracks U u relates      *)
(* membership in U to a test u on compactified momenta. A product rule       *)
(* (RH_RESONANCE_PROPAGATE_TAGGED_MUL) reduces the tag of a product to       *)
(* geometric checks in the plane, and bands of a window are tracked by the   *)
(* same inequalities on the extended horizontal coordinate                   *)
(* (RH_RESONANCE_PROPAGATE_WINDOW_TRACKS_BAND).                              *)
(*                                                                           *)
(* Encoding.                                                                 *)
(*  - Spectral algebras: RH/rh_activation_transfer_defs.ml (the predicate    *)
(*    rh_spectral_algebra k m A alg spec; passing a tag is                   *)
(*    rh_spectral_algebra_pass spec). A tag depends on the algebra only      *)
(*    through its spectra: rh_resonance_propagate_tagged spec i x U, for     *)
(*    U:real^2->bool. The test of rh_resonance_propagate_tracks U u is       *)
(*    u:momentum->bool.                                                      *)
(*  - Rigid approximation: RH/rh_clock_geometry_rigid.ml (the net            *)
(*    rh_momentum_rigid P on real^2; stable predicates are                   *)
(*    rh_momentum_stable); eventually is eventually along the net.           *)
(*  - Windows of RH/rh_resonance_propagate_band.ml: a window w:real#real,    *)
(*    its trims and bands; that the extended real rh_momentum_s P is the     *)
(*    real s is rh_momentum_s P = lib_ereal s.                               *)
(*  - The complement of X is (:real^2) DIFF X.                               *)
(*  - RH_RESONANCE_PROPAGATE_TAGGED_MUL assumes rh_spectral_algebra and x,   *)
(*    y in the carrier; RH_RESONANCE_PROPAGATE_WINDOW_TRACKS_BAND needs no   *)
(*    window validity.                                                       *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_resonance_propagate_band.ml";;
needs "RH/rh_clock_geometry_rigid.ml";;
needs "RH/rh_activation_transfer_momentum.ml";;
needs "RH/rh_activation_transfer_spectral_algebra.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Tags on regions and tracking tests.                                       *)
(* ------------------------------------------------------------------------- *)

let rh_resonance_propagate_tagged = new_definition
 `rh_resonance_propagate_tagged (spec:num->B->momentum->bool) (i:num) (x:B)
                                (U:real^2->bool) <=>
    !P:momentum.
       eventually (\p. p IN U ==> rh_spectral_algebra_pass spec i x P)
                  (rh_momentum_rigid P)`;;

let rh_resonance_propagate_tracks = new_definition
 `rh_resonance_propagate_tracks (U:real^2->bool) (u:momentum->bool) <=>
    !P:momentum. eventually (\p. p IN U <=> u P) (rh_momentum_rigid P)`;;

let RH_RESONANCE_PROPAGATE_TRACKS_OF_STABLE = prove
 (`!(U:real^2->bool) (u:momentum->bool).
        rh_momentum_stable u /\ (!p. p IN U <=> u (rh_momentum_of p))
        ==> rh_resonance_propagate_tracks U u`,
  ASM_SIMP_TAC[rh_momentum_stable; rh_resonance_propagate_tracks]);;

let RH_RESONANCE_PROPAGATE_TRACKS_INTER = prove
 (`!(U:real^2->bool) V (u:momentum->bool) v.
        rh_resonance_propagate_tracks U u /\ rh_resonance_propagate_tracks V v
        ==> rh_resonance_propagate_tracks (U INTER V) (\P. u P /\ v P)`,
  REWRITE_TAC[rh_resonance_propagate_tracks] THEN REPEAT STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `P:momentum`)) THEN
  REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
  ASM_SMT_TAC[EVENTUALLY_MONO]);;

let RH_RESONANCE_PROPAGATE_TRACKS_TAGGED_IFF = prove
 (`!(spec:num->B->momentum->bool) i x (U:real^2->bool) (u:momentum->bool).
        rh_resonance_propagate_tracks U u
        ==> (rh_resonance_propagate_tagged spec i x U <=>
             !P. u P ==> rh_spectral_algebra_pass spec i x P)`,
  REWRITE_TAC[rh_resonance_propagate_tracks; rh_resonance_propagate_tagged] THEN
  REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THEN X_GEN_TAC `P:momentum` THENL
   [ASM_SMT_TAC[EVENTUALLY_HAPPENS; EVENTUALLY_AND; RH_MOMENTUM_RIGID_NE_BOT];
    ASM_SMT_TAC[EVENTUALLY_MONO]]);;

let RH_RESONANCE_PROPAGATE_TAGGED_SUBSET = prove
 (`!(spec:num->B->momentum->bool) i x (U:real^2->bool) V.
        rh_resonance_propagate_tagged spec i x U /\ V SUBSET U
        ==> rh_resonance_propagate_tagged spec i x V`,
  ASM_SMT_TAC[rh_resonance_propagate_tagged; EVENTUALLY_MONO]);;

let RH_RESONANCE_PROPAGATE_TAGGED_UNION = prove
 (`!(spec:num->B->momentum->bool) i x (U:real^2->bool) V.
        rh_resonance_propagate_tagged spec i x U /\
        rh_resonance_propagate_tagged spec i x V
        ==> rh_resonance_propagate_tagged spec i x (U UNION V)`,
  REWRITE_TAC[rh_resonance_propagate_tagged] THEN REPEAT STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `P:momentum`)) THEN
  REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
  ASM_SMT_TAC[EVENTUALLY_MONO]);;

(* ------------------------------------------------------------------------- *)
(* The product rule.                                                         *)
(* ------------------------------------------------------------------------- *)

let RH_RESONANCE_PROPAGATE_TAGGED_MUL = prove
 (`!(k:K ring) m (A:B ring) alg spec i j x y (U:real^2->bool) V X Y W
    (w:momentum->bool).
        rh_spectral_algebra k m A alg spec /\
        x IN ring_carrier A /\ y IN ring_carrier A /\
        rh_resonance_propagate_tagged spec i x U /\
        rh_resonance_propagate_tagged spec j y V /\
        rh_resonance_propagate_tagged spec m x ((:real^2) DIFF X) /\
        rh_resonance_propagate_tagged spec m y ((:real^2) DIFF Y) /\
        rh_resonance_propagate_tracks W w /\ ~(vec 0 IN W) /\
        (!p q. p + q IN W /\ p IN X /\ q IN Y ==> p IN U /\ q IN V)
        ==> rh_resonance_propagate_tagged spec (i + j) (ring_mul A x y) W`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_SPECTRAL_ALGEBRA_AXIOMS) THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP RH_RESONANCE_PROPAGATE_TRACKS_TAGGED_IFF th]) THEN
  X_GEN_TAC `P:momentum` THEN DISCH_TAC THEN
  REWRITE_TAC[rh_spectral_algebra_pass] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i + j:num`; `x:B`; `y:B`; `P:momentum`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[LEFT_IMP_EXISTS_THM]] THEN
  MAP_EVERY X_GEN_TAC [`PX:momentum`; `PY:momentum`; `a:num`; `b:num`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `eventually (\p:real^2. p IN W) (rh_momentum_rigid P)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_resonance_propagate_tracks; EVENTUALLY_MONO];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(PX = rh_momentum_zero) \/ ~(PY = rh_momentum_zero)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_MOMENTUM_SUMS_TO_ZERO_RIGHT; RH_MOMENTUM_OF_ZERO;
     RH_MOMENTUM_RIGID_OF];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`PX:momentum`; `PY:momentum`; `P:momentum`;
    `\p:real^2. (p IN (:real^2) DIFF X
                 ==> rh_spectral_algebra_pass spec m (x:B) PX) /\
                (p IN U ==> rh_spectral_algebra_pass spec i x PX)`;
    `\q:real^2. (q IN (:real^2) DIFF Y
                 ==> rh_spectral_algebra_pass spec m (y:B) PY) /\
                (q IN V ==> rh_spectral_algebra_pass spec j y PY)`;
    `\p:real^2. p IN W`] RH_MOMENTUM_SUMS_TO_REALIZE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[EVENTUALLY_AND] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[rh_resonance_propagate_tagged]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:real^2` (X_CHOOSE_THEN `q:real^2`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `(p:real^2) IN U /\ (q:real^2) IN V` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_spectral_algebra_pass]; ALL_TAC] THEN
  SUBGOAL_THEN `(i:num) <= a /\ (j:num) <= b` MP_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[rh_spectral_algebra_pass]) THEN
    REWRITE_TAC[GSYM NOT_LT] THEN CONJ_TAC THEN DISCH_TAC THEN
    ASM_MESON_TAC[SUBSET; ARITH_RULE `(a:num) < i ==> a + 1 <= i`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(a + b:num) < i + j` MP_TAC THENL [ASM_SMT_TAC[]; ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Bands of a window are tracked by their extended inequalities.             *)
(* ------------------------------------------------------------------------- *)

let RH_RESONANCE_PROPAGATE_WINDOW_TRACKS_BAND = prove
 (`!(p:num#real) (w:real#real) i h.
        0 < i
        ==> rh_resonance_propagate_tracks
              (rh_resonance_propagate_window_band p w i h)
              (\P. ?s. rh_momentum_s P = lib_ereal s /\
                       s / &i IN rh_resonance_propagate_window_trims p w h)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_resonance_propagate_tracks] THEN
  X_GEN_TAC `P:momentum` THEN
  ABBREV_TAC
   `L = (FST(w:real#real) + &h * inv(rh_resonance_params_b p pow 8)) * &i` THEN
  ABBREV_TAC
   `R = (SND(w:real#real) - &h * inv(rh_resonance_params_b p pow 8)) * &i` THEN
  SUBGOAL_THEN
   `!s. s / &i IN rh_resonance_propagate_window_trims p w h <=>
        L <= s /\ s <= R`
  (fun th -> REWRITE_TAC[rh_resonance_propagate_window_band; IN_ELIM_THM;
                         th]) THENL
   [ASM_SMT_TAC[rh_resonance_propagate_window_trims; IN_REAL_INTERVAL;
     REAL_LE_RDIV_EQ; REAL_LE_LDIV_EQ];
    ALL_TAC] THEN
  MP_TAC RH_MOMENTUM_STABLE_OBS_S THEN
  REWRITE_TAC[rh_momentum_stable_obs; rh_momentum_stable] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o SPECL [`R:real`; `P:momentum`])
                             (MP_TAC o SPECL [`L:real`; `P:momentum`])) THEN
  REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  REWRITE_TAC[RH_MOMENTUM_OF_S; LIB_EREAL_LE] THEN
  STRIP_TAC THEN
  MP_TAC(SPEC `rh_momentum_s P` LIB_EREAL_CASES) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[LIB_EREAL_LE; LIB_EREAL_DISTINCT_ALL] THEN
  MESON_TAC[]);;
