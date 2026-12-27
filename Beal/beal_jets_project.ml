(* ========================================================================= *)
(* A sequence of finite rings written as a quotient of a shape over the      *)
(* stage rings of a scaled model, compatibly with the window probes of all   *)
(* strips (beal_jets_build_project), and the bounded probes obtained by      *)
(* pushing the windows down to the quotient                                  *)
(* (beal_jets_build_project_heights) with their capacity, their pull, their  *)
(* values, products and gates.                                               *)
(*                                                                           *)
(*   beal_jets_build_project Z b a S Y q                                     *)
(*                               the predicate; its five conjuncts are       *)
(*                               BEAL_JETS_BUILD_PROJECT_HOM, _PROJECT_POS,  *)
(*                               _PROJECT_SURJ, _PROJECT_MUL, _PROJECT_KILLS *)
(*   BEAL_JETS_BUILD_RADIAL_STRIP, _ENERGY_STRIP                             *)
(*                               the dilated strip                           *)
(*   BEAL_JETS_BUILD_PROJECT_TRACKS_WIN, _PROJECT_PULL_PUSH,                 *)
(*   _PROJECT_LEN_PUSH           the window and its push                     *)
(*   beal_jets_build_project_heights Z a S Y q si g                          *)
(*                               the descended height probe                  *)
(*                               (BEAL_JETS_BUILD_PROJECT_HEIGHTS: a bounded *)
(*                               probe)                                      *)
(*   BEAL_JETS_BUILD_PROJECT_CAP, _PROJECT_PULL, _PROJECT_TRACKS,            *)
(*   _PROJECT_HAS, _PROJECT_HAS_FOCUS, _PROJECT_HAS_MUL, _PROJECT_GATE       *)
(*                               its capacity, pull, values, products, gates *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - A scaled model is Z:beal_sm with beal_sm_scaled_model k v kappa Z; the  *)
(*   window laws are the hypothesis beal_sm_window_laws k v kappa Z of the   *)
(*   statements on a project; a budget is b:beal_budget, and a strip is a    *)
(*   function g with beal_jets_strip b g.                                    *)
(* - A shape S is a code; the shape over a stage ring is the set of codes    *)
(*   beal_prof_shape_x S (beal_sm_r Z z) with the group                      *)
(*   beal_prof_shape_xgroup S (beal_sm_r Z z), the family of groups of the   *)
(*   window probes beal_sm_win Z si S (&0) f.                                *)
(* - The sequence of rings is Y:beal_sm_iota->(idx)ring; a probe with values *)
(*   in Y lives on \z. ring_additive_group (Y z); that the rings are finite  *)
(*   is the hypothesis !z. FINITE (ring_carrier (Y z)) of the statements on  *)
(*   a project.                                                              *)
(* - The quotient maps are q:beal_sm_iota->idx->idx.                         *)
(*   beal_jets_build_project is a conjunction: FIRST THE TYPING OF q (a      *)
(*   group homomorphism from the group of the shape to the additive group of *)
(*   Y z, at every z), then 0 < a, that q is onto, that q is multiplicative, *)
(*   and that the window of a dilated strip has every value of the tap at    *)
(*   the zero site that q kills; so one hypothesis carries the parameter and *)
(*   its laws. It does not contain the validity of Z, b or the finiteness of *)
(*   Y. The bilinear map of the multiplicativity is a code be with           *)
(*   beal_prof_shape_bilin S S S be, acting by                               *)
(*   beal_prof_shape_bilin_xf S S S be (beal_sm_r Z z).                      *)
(* - beal_jets_build_project_heights Z a S Y q si g is the push of the       *)
(*   window along q (beal_pc_probe_push of                                   *)
(*   Beal/beal_probe_calculus_push.ml); that it is a bounded probe is the    *)
(*   typing statement BEAL_JETS_BUILD_PROJECT_HEIGHTS. Its arguments are the *)
(*   data Z a S Y q (not the budget), then si g.                             *)
(* - The dimension of the shape is beal_prof_shape_dim S; the area of a      *)
(*   strip is beal_jets_strip_area g; the scale is                           *)
(*   beal_pc_b_probe_scale (beal_sm_uu Z) si r; a length is a sequence up to *)
(*   beal_asym_eq.                                                           *)
(* - The product of world values in Y is pointwise ring_mul (Y z); a         *)
(*   sequence of scalars in the carriers is zz.                              *)
(* - An angle is d:beal_angle with beal_angle_left, _right, _mid, _all       *)
(*   (Beal/beal_angle.ml); the gate of strips is beal_jets_strip_gate.       *)
(* - BEAL_JETS_BUILD_ENERGY_STRIP is a fact about functions: no strip        *)
(*   hypothesis.                                                             *)
(* - BEAL_JETS_BUILD_PROJECT_HAS, _PROJECT_HAS_FOCUS: both sides are         *)
(*   normalized (probes), so the world and the typing of the values are not  *)
(*   hypotheses.                                                             *)
(* Inputs: Beal/beal_jets_build_profile.ml (beal_jets_build_tracks),         *)
(* Beal/beal_profile_laws.ml (the laws of beal_sm_win and beal_sm_view),     *)
(* Beal/beal_probe_calculus_push.ml.                                         *)
(* Lemmas: BEAL_JETS_PROJECT_DIV_DILATE (r / a as the dilation by inv a),    *)
(* _WINDOW_STRIP (the dilated strip is a window), _SETUP, _SETUP_STRIP (what *)
(* the hypotheses of the statements on a project give for the laws of the    *)
(* probe calculus), _WIN_VAL (the values of a window probe are codes of the  *)
(* shape).                                                                   *)
(* Arithmetic priority: real. No natural-number binder.                      *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_jets_build_profile.ml";;
needs "Beal/beal_profile_laws.ml";;
needs "Beal/beal_probe_calculus_push.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Stages written as quotients of a shape.                                   *)
(* ------------------------------------------------------------------------- *)

(* A stage writable as a quotient of a shape, supporting all strips. The     *)
(* conjuncts: the typing of q, 0 < a, q is onto, q is multiplicative, the    *)
(* condition on what q kills.                                                *)
let beal_jets_build_project = new_definition
 `beal_jets_build_project (Z:beal_sm) (b:beal_budget) (a:real)
                          (S:beal_shape) (Y:beal_sm_iota->(idx)ring)
                          (q:beal_sm_iota->idx->idx) <=>
    (!z. group_homomorphism
           (beal_prof_shape_xgroup S (beal_sm_r Z z),
            ring_additive_group (Y z)) (q z)) /\
    &0 < a /\
    (!z y. y IN ring_carrier (Y z)
           ==> ?x. x IN beal_prof_shape_x S (beal_sm_r Z z) /\ q z x = y) /\
    (?be. beal_prof_shape_bilin S S S be /\
          !z x y. x IN beal_prof_shape_x S (beal_sm_r Z z) /\
                  y IN beal_prof_shape_x S (beal_sm_r Z z)
                  ==> q z (beal_prof_shape_bilin_xf S S S be (beal_sm_r Z z)
                             x y) =
                      ring_mul (Y z) (q z x) (q z y)) /\
    (!si g W x.
        beal_jets_strip b g /\
        beal_pc_world_has W
          (beal_pc_probe_tap (beal_sm_series Z) si
             (\z. beal_prof_shape_xgroup S (beal_sm_r Z z)) (vec 0)) x /\
        (!z w. q z (x z w) = ring_0 (Y z))
        ==> beal_pc_world_has W
              (beal_sm_win Z si S (&0) (\r. g (r / a))) x)`;;

(* the typing of q *)
let BEAL_JETS_BUILD_PROJECT_HOM = prove
 (`!(Z:beal_sm) b a S Y q.
        beal_jets_build_project Z b a S Y q
        ==> (!z. group_homomorphism
                   (beal_prof_shape_xgroup S (beal_sm_r Z z),
                    ring_additive_group (Y z)) (q z))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_jets_build_project] THEN
  DISCH_THEN(ACCEPT_TAC o el 0 o CONJUNCTS));;

let BEAL_JETS_BUILD_PROJECT_POS = prove
 (`!(Z:beal_sm) b a S Y q.
        beal_jets_build_project Z b a S Y q ==> &0 < a`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_jets_build_project] THEN
  DISCH_THEN(ACCEPT_TAC o el 1 o CONJUNCTS));;

let BEAL_JETS_BUILD_PROJECT_SURJ = prove
 (`!(Z:beal_sm) b a S Y q.
        beal_jets_build_project Z b a S Y q
        ==> (!z y. y IN ring_carrier (Y z)
                   ==> ?x. x IN beal_prof_shape_x S (beal_sm_r Z z) /\
                           q z x = y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_jets_build_project] THEN
  DISCH_THEN(ACCEPT_TAC o el 2 o CONJUNCTS));;

let BEAL_JETS_BUILD_PROJECT_MUL = prove
 (`!(Z:beal_sm) b a S Y q.
        beal_jets_build_project Z b a S Y q
        ==> (?be. beal_prof_shape_bilin S S S be /\
                  !z x y. x IN beal_prof_shape_x S (beal_sm_r Z z) /\
                          y IN beal_prof_shape_x S (beal_sm_r Z z)
                          ==> q z (beal_prof_shape_bilin_xf S S S be
                                     (beal_sm_r Z z) x y) =
                              ring_mul (Y z) (q z x) (q z y))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_jets_build_project] THEN
  DISCH_THEN(ACCEPT_TAC o el 3 o CONJUNCTS));;

let BEAL_JETS_BUILD_PROJECT_KILLS = prove
 (`!(Z:beal_sm) b a S Y q.
        beal_jets_build_project Z b a S Y q
        ==> (!si g W x.
                beal_jets_strip b g /\
                beal_pc_world_has W
                  (beal_pc_probe_tap (beal_sm_series Z) si
                     (\z. beal_prof_shape_xgroup S (beal_sm_r Z z)) (vec 0))
                  x /\
                (!z w. q z (x z w) = ring_0 (Y z))
                ==> beal_pc_world_has W
                      (beal_sm_win Z si S (&0) (\r. g (r / a))) x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_jets_build_project] THEN
  DISCH_THEN(ACCEPT_TAC o el 4 o CONJUNCTS));;
(* Division by a as a dilation *)
let BEAL_JETS_PROJECT_DIV_DILATE = prove
 (`!a (g:real->real). (\r. g (r / a)) = (\r. g (inv a * r))`,
  REWRITE_TAC[FUN_EQ_THM; real_div] THEN REPEAT GEN_TAC THEN
  AP_TERM_TAC THEN REAL_ARITH_TAC);;

let BEAL_JETS_BUILD_RADIAL_STRIP = prove
 (`!b a g. &0 < a /\ beal_jets_strip b g
           ==> beal_prof_radial (&0) (\r. g (r / a))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[BEAL_JETS_PROJECT_DIV_DILATE] THEN
  MATCH_MP_TAC BEAL_PROF_RADIAL_DILATE THEN
  ASM_SIMP_TAC[REAL_LT_INV_EQ] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP BEAL_JETS_STRIP_WIN) THEN
  SIMP_TAC[beal_prof_window]);;

(* A fact about functions *)
let BEAL_JETS_BUILD_ENERGY_STRIP = prove
 (`!a (g:real->real) E E' r.
        &0 < a /\ beal_jets_strip_low g E /\ a * E <= E' /\ &0 < r
        ==> r * (g (r / a) - &0) <= E'`,
  REWRITE_TAC[beal_jets_strip_low; REAL_SUB_RZERO] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `a * E:real` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `r * g (r / a) = a * (r / a * g (r / a))` SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < a` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LT_DIV]);;

(* ------------------------------------------------------------------------- *)
(* The descended height probes.                                              *)
(* ------------------------------------------------------------------------- *)
(* The dilated strip is a window at the floor zero                           *)
let BEAL_JETS_PROJECT_WINDOW_STRIP = prove
 (`!b a g. &0 < a /\ beal_jets_strip b g
           ==> beal_prof_window (&0) (\r. g (r / a))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[BEAL_JETS_PROJECT_DIV_DILATE] THEN
  MATCH_MP_TAC BEAL_PROF_WINDOW_DILATE THEN
  ASM_SIMP_TAC[REAL_LT_INV_EQ] THEN
  ASM_MESON_TAC[BEAL_JETS_STRIP_WIN]);;

let BEAL_JETS_BUILD_PROJECT_TRACKS_WIN = prove
 (`!(k:K ring) v kappa (Z:beal_sm) b a si S F'.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        &0 < a /\
        (!g. beal_jets_strip b g
             ==> beal_pc_b_probe (beal_sm_series Z) si
                   (\z. beal_prof_shape_xgroup S (beal_sm_r Z z)) (F' g)) /\
        (!g. beal_jets_strip b g
             ==> F' g = beal_sm_win Z si S (&0) (\r. g (r / a)))
        ==> beal_jets_build_tracks b (beal_sm_series Z) si
              (\z. beal_prof_shape_xgroup S (beal_sm_r Z z)) F'`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!g. beal_jets_strip b g ==> beal_prof_radial (&0) (\r. g (r / a))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[BEAL_JETS_BUILD_RADIAL_STRIP]; ALL_TAC] THEN
  SUBGOAL_THEN `!r. &0 < r ==> &0 < r / a` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_DIV]; ALL_TAC] THEN
  REWRITE_TAC[beal_jets_build_tracks] THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`t:real`; `g0:real->real`] THEN
    REWRITE_TAC[beal_jets_strip_ceil] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[beal_pc_b_probe_ceil; BEAL_SM_WIN_LE_TAP];
    MAP_EVERY X_GEN_TAC [`f0:real->real`; `g0:real->real`; `h0:real->real`] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[BEAL_SM_WINDOW_LAWS_WIN_SUP] THEN
    MATCH_MP_TAC BEAL_SM_WIN_CONGR THEN
    MAP_EVERY EXISTS_TAC [`k:K ring`; `v:K->bool`; `kappa:real`] THEN
    ASM_SIMP_TAC[BEAL_PROF_RADIAL_SUP];
    MAP_EVERY X_GEN_TAC [`f0:real->real`; `g0:real->real`; `t:real`] THEN
    STRIP_TAC THEN
    ASM_SIMP_TAC[BEAL_PC_B_PROBE_RAW_COOL; GSYM BEAL_CONE_UP_NEG;
                 BEAL_SM_WINDOW_LAWS_WIN_SHIFT] THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV)
     [GSYM BEAL_CONE_UP_ZERO] THEN
    SUBGOAL_THEN
     `beal_prof_radial (&0 + --t) (\r. (f0:real->real) (r / a) + --t) /\
      &0 + --t <= &0`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[BEAL_PROF_RADIAL_SHIFT] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[BEAL_SM_WINDOW_LAWS_WIN_RAISE] THEN
    MATCH_MP_TAC BEAL_SM_WIN_CONGR THEN
    MAP_EVERY EXISTS_TAC [`k:K ring`; `v:K->bool`; `kappa:real`] THEN
    ASM_SIMP_TAC[BEAL_PROF_RADIAL_RAISE] THEN
    REPEAT STRIP_TAC THEN REAL_ARITH_TAC;
    REWRITE_TAC[beal_jets_curved] THEN
    MAP_EVERY X_GEN_TAC
     [`t:real`; `f0:real->real`; `g0:real->real`; `h0:real->real`] THEN
    REWRITE_TAC[beal_jets_strip_chord; IN_REAL_INTERVAL] THEN STRIP_TAC THEN
    MAP_EVERY X_GEN_TAC
     [`A:beal_sm_iota->idx->bool`; `x:beal_sm_iota->idx->idx`] THEN
    REWRITE_TAC[BEAL_PROF_SHAPE_XGROUP] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC BEAL_SM_INTERP_WIN THEN
    MAP_EVERY EXISTS_TAC [`k:K ring`; `v:K->bool`; `kappa:real`] THEN
    ASM_SIMP_TAC[beal_pc_envs; BEAL_CONE_ENV_ATOM; BEAL_CONE_ENV_TYPED_ATOM;
                 EVENTUALLY_TRUE; REAL_LE_REFL]]);;
(* What the hypotheses of the statements on a project give for the probe     *)
(* calculus                                                                  *)
let BEAL_JETS_PROJECT_SETUP = prove
 (`!(k:K ring) v kappa (Z:beal_sm) b a S Y q.
        beal_sm_scaled_model k v kappa Z /\
        (!z. FINITE (ring_carrier (Y z))) /\
        beal_jets_build_project Z b a S Y q
        ==> beal_pc_series (beal_sm_series Z) /\
            beal_pc_groups (\z. beal_prof_shape_xgroup S (beal_sm_r Z z)) /\
            beal_pc_groups (\z. ring_additive_group (Y z)) /\
            (!z. group_homomorphism
                   (beal_prof_shape_xgroup S (beal_sm_r Z z),
                    ring_additive_group (Y z)) (q z)) /\
            (!z c. c IN group_carrier (ring_additive_group (Y z))
                   ==> ?b. b IN group_carrier
                               (beal_prof_shape_xgroup S (beal_sm_r Z z)) /\
                           q z b = c) /\
            &0 < a /\
            (!si a' f. beal_pc_probe (beal_sm_series Z) si
                         (\z. beal_prof_shape_xgroup S (beal_sm_r Z z))
                         (beal_sm_win Z si S a' f))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_jets_build_project] THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[RING_ADDITIVE_GROUP; BEAL_PROF_SHAPE_XGROUP; BEAL_SM_SERIES;
               BEAL_SM_SHAPE_GROUPS; BEAL_SM_WIN] THEN
  ASM_REWRITE_TAC[beal_pc_groups; RING_ADDITIVE_GROUP;
                  ABELIAN_RING_ADDITIVE_GROUP]);;

(* The dilated strip is radial and its window lies above the tap at the zero *)
(* site                                                                      *)
let BEAL_JETS_PROJECT_SETUP_STRIP = prove
 (`!(k:K ring) v kappa (Z:beal_sm) b a S g.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        &0 < a /\ beal_jets_strip b g
        ==> beal_prof_radial (&0) (\r. g (r / a)) /\
            (!si. beal_pc_probe_le
                    (beal_pc_probe_tap (beal_sm_series Z) si
                       (\z. beal_prof_shape_xgroup S (beal_sm_r Z z)) (vec 0))
                    (beal_sm_win Z si S (&0) (\r. g (r / a))))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_SM_TAP_LE_WIN_ZERO; BEAL_JETS_BUILD_RADIAL_STRIP]);;

let BEAL_JETS_BUILD_PROJECT_PULL_PUSH = prove
 (`!(k:K ring) v kappa (Z:beal_sm) b a S Y q si g.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        (!z. FINITE (ring_carrier (Y z))) /\
        beal_jets_build_project Z b a S Y q /\
        beal_jets_strip b g
        ==> beal_pc_probe_pull (beal_sm_series Z) si
              (\z. beal_prof_shape_xgroup S (beal_sm_r Z z))
              (\z. ring_additive_group (Y z))
              (beal_pc_probe_push (beal_sm_series Z) si
                 (\z. beal_prof_shape_xgroup S (beal_sm_r Z z))
                 (\z. ring_additive_group (Y z))
                 (beal_sm_win Z si S (&0) (\r. g (r / a))) q)
              (vec 0) q =
            beal_sm_win Z si S (&0) (\r. g (r / a))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_JETS_PROJECT_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_JETS_PROJECT_SETUP_STRIP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC BEAL_PC_PROBE_LE_ANTISYM THEN CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_PC_PROBE_PULL_PUSH_LE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[BEAL_PC_PROBE_LE_IFF] THEN
  MAP_EVERY X_GEN_TAC [`W:beal_sm_world`; `x:beal_sm_value`] THEN
  ASM_SIMP_TAC[BEAL_PC_WORLD_HAS_PULL; BEAL_PC_WORLD_HAS_PUSH;
               BEAL_PC_PROBE_PUSH] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `y:beal_sm_value` (CONJUNCTS_THEN2 ASSUME_TAC
       (ASSUME_TAC o REWRITE_RULE[FUN_EQ_THM])))) THEN
  SUBGOAL_THEN
   `beal_pc_world_has W
      (beal_pc_probe_tap (beal_sm_series (Z:beal_sm)) si
         (\z. beal_prof_shape_xgroup S (beal_sm_r Z z)) (vec 0))
      (y:beal_sm_value)`
  ASSUME_TAC THENL [ASM_MESON_TAC[BEAL_PC_PROBE_LE_IFF]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`beal_sm_series (Z:beal_sm)`; `si:beal_sector`;
    `\z. beal_prof_shape_xgroup S (beal_sm_r (Z:beal_sm) z)`;
    `beal_pc_probe_tap (beal_sm_series (Z:beal_sm)) si
       (\z. beal_prof_shape_xgroup S (beal_sm_r Z z)) (vec 0)`;
    `W:beal_sm_world`] BEAL_PC_PUSH_HAS_NORMAL) THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC `x:beal_sm_value` th) THEN
    MP_TAC(SPEC `y:beal_sm_value` th)) THEN
  ASM_SIMP_TAC[BEAL_PC_PROBE_TAP; beal_pc_val] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `beal_pc_world_has W (beal_sm_win (Z:beal_sm) si S (&0) (\r. g (r / a)))
      (beal_pc_val_sub (\z. beal_prof_shape_xgroup S (beal_sm_r Z z))
         (x:beal_sm_value) y)` ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP BEAL_JETS_BUILD_PROJECT_KILLS) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC BEAL_PC_WORLD_HAS_SUB THEN
      MAP_EVERY EXISTS_TAC [`beal_sm_series (Z:beal_sm)`; `si:beal_sector`] THEN
      ASM_SIMP_TAC[BEAL_PC_PROBE_TAP];
      ALL_TAC] THEN
    REPEAT GEN_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `z:beal_sm_iota` o
      MATCH_MP BEAL_JETS_BUILD_PROJECT_HOM) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
                RING_ADDITIVE_GROUP] THEN
    STRIP_TAC THEN
    ASM_SIMP_TAC[beal_pc_val_sub; group_div; GROUP_INV; RING_ADD_RNEG];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`beal_sm_series (Z:beal_sm)`; `W:beal_sm_world`;
    `si:beal_sector`;
    `\z. beal_prof_shape_xgroup S (beal_sm_r (Z:beal_sm) z)`;
    `beal_sm_win (Z:beal_sm) si S (&0) (\r. g (r / a))`;
    `beal_pc_val_sub (\z. beal_prof_shape_xgroup S (beal_sm_r (Z:beal_sm) z))
       (x:beal_sm_value) y`; `y:beal_sm_value`] BEAL_PC_WORLD_HAS_ADD) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; beal_pc_val_add; beal_pc_val_sub] THEN
  REPEAT GEN_TAC THEN MATCH_MP_TAC BEAL_PC_PUSH_SUB_ADD_CANCEL THEN
  ASM_REWRITE_TAC[]);;
let BEAL_JETS_BUILD_PROJECT_LEN_PUSH = prove
 (`!(k:K ring) v kappa (Z:beal_sm) b a S Y q si g.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        (!z. FINITE (ring_carrier (Y z))) /\
        beal_jets_build_project Z b a S Y q /\
        beal_jets_strip b g
        ==> beal_asym_eq (beal_sm_uu Z)
              (beal_pc_probe_len (beal_sm_series Z) si
                 (\z. ring_additive_group (Y z))
                 (beal_pc_probe_push (beal_sm_series Z) si
                    (\z. beal_prof_shape_xgroup S (beal_sm_r Z z))
                    (\z. ring_additive_group (Y z))
                    (beal_sm_win Z si S (&0) (\r. g (r / a))) q))
              (beal_pc_b_probe_scale (beal_sm_uu Z) si
                 (&(beal_prof_shape_dim S) * beal_jets_strip_area g))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_JETS_PROJECT_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_JETS_PROJECT_SETUP_STRIP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_JETS_BUILD_PROJECT_PULL_PUSH) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `beal_meas_integral_on beal_prof_log_haar (:real) (\r. g (r / a)) =
    beal_jets_strip_area g`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_JETS_PROJECT_DIV_DILATE; beal_jets_strip_area;
                 BEAL_PROF_LOG_HAAR_INTEGRAL_MUL; REAL_LT_INV_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`beal_sm_series (Z:beal_sm)`; `si:beal_sector`;
    `\z. beal_prof_shape_xgroup S (beal_sm_r (Z:beal_sm) z)`;
    `\z. ring_additive_group ((Y:beal_sm_iota->(idx)ring) z)`;
    `beal_sm_win (Z:beal_sm) si S (&0) (\r. g (r / a))`;
    `q:beal_sm_iota->idx->idx`; `(vec 0):real^2`]
   BEAL_PC_PROBE_TAP_LE_PUSH) THEN
  ASM_SIMP_TAC[] THEN
  ABBREV_TAC
   `P' = beal_pc_probe_push (beal_sm_series (Z:beal_sm)) si
           (\z. beal_prof_shape_xgroup S (beal_sm_r Z z))
           (\z. ring_additive_group ((Y:beal_sm_iota->(idx)ring) z))
           (beal_sm_win Z si S (&0) (\r. g (r / a))) q` THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `beal_pc_probe (beal_sm_series (Z:beal_sm)) si
      (\z. ring_additive_group ((Y:beal_sm_iota->(idx)ring) z)) P'`
  ASSUME_TAC THENL
   [EXPAND_TAC "P'" THEN ASM_SIMP_TAC[BEAL_PC_PROBE_PUSH]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`beal_sm_series (Z:beal_sm)`; `si:beal_sector`;
    `\z. ring_additive_group ((Y:beal_sm_iota->(idx)ring) z)`;
    `P':beal_sm_world-> beal_sm_value->bool`] BEAL_PC_PROBE_CAP_ZERO) THEN
  MP_TAC(ISPECL
   [`beal_sm_series (Z:beal_sm)`; `si:beal_sector`;
    `\z. beal_prof_shape_xgroup S (beal_sm_r (Z:beal_sm) z)`;
    `\z. ring_additive_group ((Y:beal_sm_iota->(idx)ring) z)`;
    `P':beal_sm_world-> beal_sm_value->bool`;
    `q:beal_sm_iota->idx->idx`; `(vec 0):real^2`]
   BEAL_PC_PROBE_CAP_PULL_OF_SURJECTIVE) THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`; `si:beal_sector`;
    `S:beal_shape`; `\r:real. (g:real->real) (r / a)`]
   BEAL_SM_WIN_CAP_ZERO) THEN
  ASM_SIMP_TAC[BEAL_SM_SERIES_U; EVENTUALLY_TRUE;
               BEAL_JETS_PROJECT_WINDOW_STRIP; beal_pc_b_probe_scale] THEN
  DISCH_THEN(fun t1 -> DISCH_THEN(fun t2 -> DISCH_THEN(fun t3 ->
    BEAL_ASYM_LINARITH_TAC
     [t1; t2; t3;
      REAL_ARITH
       `&(beal_prof_shape_dim S) * beal_cone_sector_mass si *
        beal_jets_strip_area g =
        beal_cone_sector_mass si *
        &(beal_prof_shape_dim S) * beal_jets_strip_area g`]))));;

(* The descended height probe *)
let beal_jets_build_project_heights = new_definition
 `beal_jets_build_project_heights (Z:beal_sm) (a:real) (S:beal_shape)
        (Y:beal_sm_iota->(idx)ring) (q:beal_sm_iota->idx->idx)
        (si:beal_sector) (g:real->real) =
    beal_pc_probe_push (beal_sm_series Z) si
      (\z. beal_prof_shape_xgroup S (beal_sm_r Z z))
      (\z. ring_additive_group (Y z))
      (beal_sm_win Z si S (&0) (\r. g (r / a))) q`;;
(* It is a bounded probe on Y                                                *)
let BEAL_JETS_BUILD_PROJECT_HEIGHTS = prove
 (`!(k:K ring) v kappa (Z:beal_sm) b a S Y q si g.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        (!z. FINITE (ring_carrier (Y z))) /\
        beal_jets_build_project Z b a S Y q /\
        beal_jets_strip b g
        ==> beal_pc_b_probe (beal_sm_series Z) si
              (\z. ring_additive_group (Y z))
              (beal_jets_build_project_heights Z a S Y q si g)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_JETS_PROJECT_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_JETS_PROJECT_SETUP_STRIP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[beal_pc_b_probe; beal_jets_build_project_heights;
               BEAL_PC_PROBE_PUSH; BEAL_PC_PROBE_TAP_LE_PUSH] THEN
  MP_TAC(SPEC_ALL BEAL_JETS_BUILD_PROJECT_LEN_PUSH) THEN
  ASM_REWRITE_TAC[beal_pc_b_probe_scale; BEAL_SM_SERIES_U; beal_asym_eq] THEN
  STRIP_TAC THEN
  EXISTS_TAC
   `beal_cone_sector_mass si *
    &(beal_prof_shape_dim S) * beal_jets_strip_area g` THEN
  ASM_REWRITE_TAC[]);;
let BEAL_JETS_BUILD_PROJECT_CAP = prove
 (`!(k:K ring) v kappa (Z:beal_sm) b a S Y q si g.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        (!z. FINITE (ring_carrier (Y z))) /\
        beal_jets_build_project Z b a S Y q /\
        beal_jets_strip b g
        ==> beal_pc_b_probe_cap (beal_sm_series Z) si
              (\z. ring_additive_group (Y z))
              (beal_jets_build_project_heights Z a S Y q si g) =
            &(beal_prof_shape_dim S) * beal_jets_strip_area g`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL [`beal_sm_uu (Z:beal_sm)`; `si:beal_sector`]
    BEAL_PC_B_PROBE_SCALE_INJ) THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_SM_SERIES) THEN
    SIMP_TAC[beal_pc_series; BEAL_SM_SERIES_U];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_ASYM_EQ_TRANS THEN
  EXISTS_TAC
   `beal_pc_probe_len (beal_sm_series (Z:beal_sm)) si
      (\z. ring_additive_group ((Y:beal_sm_iota->(idx)ring) z))
      (beal_jets_build_project_heights Z a S Y q si g)` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`beal_sm_series (Z:beal_sm)`; `si:beal_sector`;
      `\z. ring_additive_group ((Y:beal_sm_iota->(idx)ring) z)`;
      `beal_jets_build_project_heights (Z:beal_sm) a S Y q si g`]
     BEAL_PC_B_PROBE_SCALE_CAP) THEN
    ASM_SIMP_TAC[BEAL_SM_SERIES_U; BEAL_SM_SERIES;
                 BEAL_JETS_BUILD_PROJECT_HEIGHTS];
    REWRITE_TAC[beal_jets_build_project_heights] THEN
    ASM_SIMP_TAC[BEAL_JETS_BUILD_PROJECT_LEN_PUSH]]);;
let BEAL_JETS_BUILD_PROJECT_PULL = prove
 (`!(k:K ring) v kappa (Z:beal_sm) b a S Y q si g.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        (!z. FINITE (ring_carrier (Y z))) /\
        beal_jets_build_project Z b a S Y q /\
        beal_jets_strip b g
        ==> beal_pc_b_probe_pull (beal_sm_series Z) si
              (\z. beal_prof_shape_xgroup S (beal_sm_r Z z))
              (\z. ring_additive_group (Y z))
              (beal_jets_build_project_heights Z a S Y q si g) q =
            beal_sm_win Z si S (&0) (\r. g (r / a))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[beal_pc_b_probe_pull; beal_jets_build_project_heights;
               BEAL_JETS_BUILD_PROJECT_PULL_PUSH]);;
let BEAL_JETS_BUILD_PROJECT_TRACKS = prove
 (`!(k:K ring) v kappa (Z:beal_sm) b a S Y q si.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        (!z. FINITE (ring_carrier (Y z))) /\
        beal_jets_build_project Z b a S Y q
        ==> beal_jets_build_tracks b (beal_sm_series Z) si
              (\z. ring_additive_group (Y z))
              (beal_jets_build_project_heights Z a S Y q si)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_JETS_PROJECT_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC BEAL_JETS_BUILD_TRACKS_OF_PULL THEN
  MAP_EVERY EXISTS_TAC
   [`\z. beal_prof_shape_xgroup S (beal_sm_r (Z:beal_sm) z)`;
    `q:beal_sm_iota->idx->idx`] THEN
  ASM_SIMP_TAC[BEAL_JETS_BUILD_PROJECT_HEIGHTS] THEN
  MATCH_MP_TAC BEAL_JETS_BUILD_PROJECT_TRACKS_WIN THEN
  MAP_EVERY EXISTS_TAC
   [`k:K ring`; `v:K->bool`; `kappa:real`; `a:real`] THEN
  ASM_SIMP_TAC[BEAL_PC_B_PROBE_PULL; BEAL_JETS_BUILD_PROJECT_HEIGHTS] THEN
  ASM_SIMP_TAC[BEAL_JETS_BUILD_PROJECT_PULL]);;
let BEAL_JETS_BUILD_PROJECT_HAS = prove
 (`!(k:K ring) v kappa (Z:beal_sm) b a S Y q si g W x.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        (!z. FINITE (ring_carrier (Y z))) /\
        beal_jets_build_project Z b a S Y q /\
        beal_jets_strip b g
        ==> (beal_pc_world_has W
               (beal_jets_build_project_heights Z a S Y q si g) x <=>
             ?x'. beal_pc_world_has W
                    (beal_sm_win Z si S (&0) (\r. g (r / a))) x' /\
                  (\z w. q z (x' z w)) = x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_JETS_PROJECT_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[beal_jets_build_project_heights] THEN
  MATCH_MP_TAC BEAL_PC_WORLD_HAS_PUSH THEN ASM_REWRITE_TAC[]);;
let BEAL_JETS_BUILD_PROJECT_HAS_FOCUS = prove
 (`!(k:K ring) v kappa (Z:beal_sm) b a S Y q c g W x.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        (!z. FINITE (ring_carrier (Y z))) /\
        beal_jets_build_project Z b a S Y q /\
        beal_jets_strip b g
        ==> (beal_pc_world_has W
               (beal_sm_view Z c S (&0) (\r. g (r / a))) x <=>
             beal_pc_world_has W
               (beal_pc_probe_tap (beal_sm_series Z) (beal_cut_i c)
                  (\z. beal_prof_shape_xgroup S (beal_sm_r Z z)) (vec 0)) x /\
             beal_pc_world_has W
               (beal_pc_probe_focus (beal_sm_series Z) (beal_cut_j c)
                  (\z. ring_additive_group (Y z))
                  (beal_jets_build_project_heights Z a S Y q (beal_cut_j c) g)
                  (beal_cut_i c) (vec 0))
               (\z w. q z (x z w)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_JETS_PROJECT_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[beal_sm_view; BEAL_CONE_UP_ZERO] THEN
  MAP_EVERY (MP_TAC o ISPECL
   [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`; `b:beal_budget`;
    `a:real`; `S:beal_shape`; `Y:beal_sm_iota->(idx)ring`;
    `q:beal_sm_iota->idx->idx`; `beal_cut_j c`; `g:real->real`])
   [BEAL_JETS_BUILD_PROJECT_HEIGHTS; BEAL_JETS_BUILD_PROJECT_PULL] THEN
  ASM_REWRITE_TAC[beal_pc_b_probe_pull] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP BEAL_PC_B_PROBE_RAW) THEN
  ASM_SIMP_TAC[GSYM BEAL_PC_PROBE_PULL_FOCUS; BEAL_CUT_LE;
               BEAL_PC_WORLD_HAS_PULL; BEAL_PC_PROBE_FOCUS]);;
(* A value that a window probe supplies lies in the codes of the shape       *)
let BEAL_JETS_PROJECT_WIN_VAL = prove
 (`!(k:K ring) v kappa (Z:beal_sm) si S a f W x.
        beal_sm_scaled_model k v kappa Z /\
        beal_pc_world_has W (beal_sm_win Z si S a f) x
        ==> !z w. x z w IN beal_prof_shape_x S (beal_sm_r Z z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`beal_sm_series (Z:beal_sm)`; `si:beal_sector`;
    `\z. beal_prof_shape_xgroup S (beal_sm_r (Z:beal_sm) z)`;
    `beal_sm_win (Z:beal_sm) si S a f`] BEAL_PC_PUSH_HAS_NORMAL) THEN
  DISCH_THEN(MP_TAC o SPEC_ALL) THEN
  ASM_SIMP_TAC[BEAL_SM_WIN; beal_pc_val; BEAL_PROF_SHAPE_XGROUP]);;

let BEAL_JETS_BUILD_PROJECT_HAS_MUL = prove
 (`!(k:K ring) v kappa (Z:beal_sm) b a S Y q si g W zz x.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        (!z. FINITE (ring_carrier (Y z))) /\
        beal_jets_build_project Z b a S Y q /\
        beal_jets_strip b g /\
        (!z. zz z IN ring_carrier (Y z)) /\
        beal_pc_world_has W
          (beal_jets_build_project_heights Z a S Y q si g) x
        ==> beal_pc_world_has W
              (beal_jets_build_project_heights Z a S Y q si g)
              (\z w. ring_mul (Y z) (zz z) (x z w))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_JETS_PROJECT_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_JETS_PROJECT_SETUP_STRIP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_JETS_BUILD_PROJECT_MUL) THEN
  DISCH_THEN(X_CHOOSE_THEN `be:beal_shape_bilin` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `?t. !z. t z IN beal_prof_shape_x S (beal_sm_r (Z:beal_sm) z) /\
            (q:beal_sm_iota->idx->idx) z (t z) =
            (zz:beal_sm_iota->idx) z`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN
    ASM_MESON_TAC[BEAL_JETS_BUILD_PROJECT_SURJ];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_JETS_BUILD_PROJECT_HAS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x':beal_sm_value`
    (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
  ASM_SIMP_TAC[BEAL_JETS_BUILD_PROJECT_HAS] THEN
  EXISTS_TAC
   `\(z:beal_sm_iota) (w:beal_sm_samples).
      beal_prof_shape_bilin_xf S S S be (beal_sm_r (Z:beal_sm) z)
        ((t:beal_sm_iota->idx) z)
        ((x':beal_sm_value) z w)` THEN
  ASM_SIMP_TAC[FUN_EQ_THM; BEAL_JETS_PROJECT_WIN_VAL] THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`si:beal_sector`; `S:beal_shape`; `S:beal_shape`; `S:beal_shape`; `&0`;
    `\r:real. (g:real->real) (r / a)`; `be:beal_shape_bilin`;
    `t:beal_sm_iota->idx`] o
   MATCH_MP BEAL_SM_WINDOW_LAWS_WIN_PULL_BILIN_LE) THEN
  ASM_REWRITE_TAC[BEAL_PC_PROBE_LE_IFF] THEN
  DISCH_THEN(fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
  ASM_SIMP_TAC[BEAL_PC_WORLD_HAS_PULL; BEAL_PROF_SHAPE_BILIN_XF]);;
let BEAL_JETS_BUILD_PROJECT_GATE = prove
 (`!(k:K ring) v kappa (Z:beal_sm) b a S Y q d f g h W x y.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        (!z. FINITE (ring_carrier (Y z))) /\
        beal_jets_build_project Z b a S Y q /\
        beal_jets_strip b f /\ beal_jets_strip b g /\ beal_jets_strip b h /\
        beal_jets_strip_gate d f g h /\
        beal_pc_world_has W
          (beal_jets_build_project_heights Z a S Y q (beal_angle_left d) f)
          x /\
        beal_pc_world_has W
          (beal_jets_build_project_heights Z a S Y q (beal_angle_right d) g)
          y
        ==> beal_pc_world_has W
              (beal_pc_probe_focus (beal_sm_series Z) (beal_angle_mid d)
                 (\z. ring_additive_group (Y z))
                 (beal_jets_build_project_heights Z a S Y q
                    (beal_angle_mid d) h)
                 (beal_angle_all d) (vec 0))
              (\z w. ring_mul (Y z) (x z w) (y z w))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_JETS_PROJECT_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_prof_energy_le (beal_angle_left d) (beal_angle_right d)
      (beal_angle_mid d) (\r. f (r / a)) (\r. g (r / a)) (\r. h (r / a))`
  ASSUME_TAC THENL
   [REWRITE_TAC[BEAL_JETS_PROJECT_DIV_DILATE] THEN
    MATCH_MP_TAC BEAL_PROF_ENERGY_LE_DILATE THEN
    ASM_REWRITE_TAC[REAL_LT_INV_EQ] THEN
    REWRITE_TAC[beal_prof_energy_le] THEN
    MAP_EVERY X_GEN_TAC
     [`x0:real`; `y0:real`; `z0:real`; `r1:real`; `r2:real`; `r:real`] THEN
    STRIP_TAC THEN
    UNDISCH_TAC `beal_jets_strip_gate d f g h` THEN
    REWRITE_TAC[beal_jets_strip_gate] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC BEAL_ANGLE_RADII THEN
    MAP_EVERY EXISTS_TAC [`x0:real`; `y0:real`; `z0:real`] THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_JETS_BUILD_PROJECT_MUL) THEN
  DISCH_THEN(X_CHOOSE_THEN `be:beal_shape_bilin` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`; `b:beal_budget`;
    `a:real`; `S:beal_shape`; `Y:beal_sm_iota->(idx)ring`;
    `q:beal_sm_iota->idx->idx`] BEAL_JETS_BUILD_PROJECT_HAS) THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPECL [`beal_angle_left d`; `f:real->real`; `W:beal_sm_world`;
      `x:beal_sm_value`] th) THEN
    MP_TAC(SPECL [`beal_angle_right d`; `g:real->real`; `W:beal_sm_world`;
      `y:beal_sm_value`] th)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y':beal_sm_value`
    (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
  DISCH_THEN(X_CHOOSE_THEN `x':beal_sm_value`
    (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
  MP_TAC(ISPECL [`beal_angle_all d`; `beal_angle_mid d`] BEAL_CUT_MK) THEN
  REWRITE_TAC[BEAL_ANGLE_MID_LE] THEN
  ABBREV_TAC `c = beal_cut_mk (beal_angle_all d) (beal_angle_mid d)` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`;
    `W:beal_sm_world`; `beal_angle_left d`;
    `beal_angle_right d`; `c:beal_cut`; `S:beal_shape`; `S:beal_shape`;
    `S:beal_shape`; `&0`; `\r:real. (f:real->real) (r / a)`;
    `\r:real. (g:real->real) (r / a)`; `\r:real. (h:real->real) (r / a)`;
    `be:beal_shape_bilin`; `x':beal_sm_value`; `y':beal_sm_value`]
   BEAL_SM_HAS_VIEW_BILIN) THEN
  ASM_SIMP_TAC[BEAL_ANGLE_LEFT_LE; BEAL_ANGLE_RIGHT_LE;
               BEAL_JETS_BUILD_RADIAL_STRIP] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`; `b:beal_budget`;
    `a:real`; `S:beal_shape`; `Y:beal_sm_iota->(idx)ring`;
    `q:beal_sm_iota->idx->idx`; `c:beal_cut`; `h:real->real`;
    `W:beal_sm_world`] BEAL_JETS_BUILD_PROJECT_HAS_FOCUS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[FUN_EQ_THM; BEAL_JETS_PROJECT_WIN_VAL]);;

type_invention_error := false;;
