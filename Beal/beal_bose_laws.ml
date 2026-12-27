(* ========================================================================= *)
(* The remaining six of the query laws beal_lm_query_laws of a local model   *)
(* (the pullback of a query along the scaling by a lab scalar and along a    *)
(* unary map of shapes, bilinear maps, interpolation in the site and the     *)
(* score, the Vandermonde rescue of a tap) and, with the ten of              *)
(* Beal/beal_bose_shears.ml, Beal/beal_bose_floor.ml and                     *)
(* Beal/beal_bose_coordinate.ml, the theorem BEAL_LM_BOSE_IMPL_QUERY_LAWS:   *)
(* every local model has the query laws. The file has no definition.         *)
(*                                                                           *)
(* Encoding: as in Beal/beal_bose.ml (the law predicates),                   *)
(* Beal/beal_bose_shears.ml, Beal/beal_bose_floor.ml,                        *)
(* Beal/beal_bose_coordinate.ml.                                             *)
(* - The six laws of the file (BEAL_LM_BOSE_IMPL_PULL_QUERY_SCALE,           *)
(*   _PULL_QUERY_UNARY_LE, _PULL_QUERY_UNARY, _HAS_QUERY_BILIN,              *)
(*   _QUERY_INTERP, _UB_TAP_READ_ASK) have exactly the text of the conjuncts *)
(*   of beal_lm_query_laws (Beal/beal_bose.ml) under the hypothesis          *)
(*   beal_lm_local_model p Lm. So the parameter t of the interpolation has   *)
(*   &0 <= t /\ t <= &1, the second and third shapes are S', S'', that the   *)
(*   unary map g reflects is beal_prof_shape_unary_reflects (:B) .., the     *)
(*   finite set Y of BEAL_LM_BOSE_IMPL_UB_TAP_READ_ASK is a finite set of    *)
(*   idx, and the maps of readings are typed at every index.                 *)
(* - BEAL_LM_BOSE_IMPL_REALIZES_UNARY, _INTERP_TEST: the test of a probe is  *)
(*   beal_lm_bose_impl_test of Beal/beal_bose_floor.ml; the reading lives on *)
(*   the atom environments of the carriers of the groups of the query,       *)
(*   \i. beal_cone_env_atom si (group_carrier (beal_prof_shape_xgroup S      *)
(*   (beal_lm_r Lm i))) (the form that the definition of the test unfolds    *)
(*   to), and the bodies on beal_prof_shape_x S (beal_lm_r Lm i), the same   *)
(*   set (BEAL_PROF_SHAPE_XGROUP), as in                                     *)
(*   BEAL_LM_BOSE_IMPL_REALIZES_TEST_LEG.                                    *)
(*   In BEAL_LM_BOSE_IMPL_REALIZES_UNARY the last argument of                *)
(*   beal_lm_bose_impl_weighted is                                           *)
(*   \x. beal_prof_shape_unary_f g (beal_lm_bose_impl_stage Lm i)            *)
(*   (beal_lm_bose_impl_select Lm i S x): the map of g over the stage ring,  *)
(*   applied to the chosen lift of the element x of the carrier; on the      *)
(*   carriers the map of g is beal_prof_shape_unary_xf.                      *)
(* - BEAL_LM_BOSE_IMPL_READ_BILIN: the fresh letter of the pairs is the set  *)
(*   ixprod (beal_prof_shape_x S ..) (beal_prof_shape_x S' ..) with the      *)
(*   projections ixfst, ixsnd; the order of readings is beal_pc_read_le, the *)
(*   sup beal_pc_read_sup.                                                   *)
(* - BEAL_LM_BOSE_IMPL_SELECT_ID: beal_lm_bose_impl_select Lm i              *)
(*   Beal_shape_id x is a vector of dimension 1 over the stage ring; its     *)
(*   value in B is its coordinate 0. The theorem holds for every x (by       *)
(*   unfolding).                                                             *)
(* - BEAL_LM_BOSE_IMPL_REALIZES_ASK_LIFT, _INTERP_ASK: A is a family of      *)
(*   environments with beal_pc_envs A; f maps the carrier of A i into        *)
(*   ring_carrier (beal_lm_r Lm i) at every i.                               *)
(* - BEAL_LM_BOSE_IMPL_QUERY_LAWS is the law in the form in which it is      *)
(*   applied: !p Lm. beal_lm_local_model p Lm ==> beal_lm_query_laws p Lm    *)
(*   (a single law is BEAL_LM_QUERY_LAWS_... of it).                         *)
(* - The file is below the Bose laws of Beal/beal_bose_existence.ml and      *)
(*   proves part of them: beal_lm_query_laws is a conjunct of                *)
(*   beal_lm_bose_laws.                                                      *)
(* Inputs: Beal/beal_bose_coordinate.ml, Beal/beal_bose.ml,                  *)
(* Beal/beal_bose_newton.ml (BEAL_BOSE_SLICE_RESCUE_LABEL, for the proof of  *)
(* BEAL_LM_BOSE_IMPL_UB_TAP_READ_ASK), Beal/beal_cone.ml (the laws           *)
(* BEAL_CONE_COSTS_...).                                                     *)
(* The auxiliary lemmas of the proofs (BEAL_BOSE_LAWS_SUPPORT_ENVS,          *)
(* _TEST, _UNARY, _LIFT_INT) are in Beal/beal_bose_laws_a.ml,                *)
(* which this file needs. Lemmas of the proofs in this file:                 *)
(* BEAL_LM_BOSE_IMPL_SCALE_SELECT, _UNARY_SELECT, _BILIN_SELECT (a map of    *)
(* shapes on the carriers and on the chosen lifts: typing, and the value of  *)
(* the lift under the reduction), _HAS_QUERY_ZERO (a value that a world has  *)
(* in a query with floor at the origin), _FRAME_LE_ADD (any price model).    *)
(* Arithmetic priority: real; natural number variables are annotated.        *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_bose_coordinate.ml";;
needs "Beal/beal_bose.ml";;
needs "Beal/beal_bose_newton.ml";;
needs "Beal/beal_cone.ml";;
needs "Beal/beal_bose_laws_a.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Pulling a query back along the scaling by a lab scalar and along a unary  *)
(* map of shapes.                                                            *)
(* ------------------------------------------------------------------------- *)

(* the scaling by a lab scalar on the carriers and on the chosen lifts:      *)
(* typing, and the value of the lift under the reduction                     *)
let BEAL_LM_BOSE_IMPL_SCALE_SELECT = prove
 (`!p (Lm:beal_lm) i S u x.
        beal_lm_local_model p Lm /\ x IN beal_prof_shape_x S (beal_lm_r Lm i)
        ==> beal_prof_shape_xscale S (beal_lm_r Lm i) (beal_lm_red Lm i u) x IN
            beal_prof_shape_x S (beal_lm_r Lm i) /\
            beal_prof_shape_scale S (beal_lm_bose_impl_stage Lm i)
              (beal_lm_bose_impl_approx_stage Lm i u)
              (beal_lm_bose_impl_select Lm i S x) IN
            group_carrier
              (beal_prof_shape_group S (beal_lm_bose_impl_stage Lm i)) /\
            (u IN beal_lm_s Lm i
             ==> beal_prof_shape_map S (beal_lm_pi Lm i)
                   (beal_prof_shape_scale S (beal_lm_bose_impl_stage Lm i)
                      (beal_lm_bose_impl_approx_stage Lm i u)
                      (beal_lm_bose_impl_select Lm i S x)) =
                 beal_prof_shape_vec S (beal_lm_r Lm i)
                   (beal_prof_shape_xscale S (beal_lm_r Lm i)
                      (beal_lm_red Lm i u) x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_LM_BOSE_IMPL_SETTING) THEN
  MP_TAC(ISPECL [`S:beal_shape`; `beal_lm_r (Lm:beal_lm) i`;
                 `beal_lm_red (Lm:beal_lm) i u`] BEAL_PROF_SHAPE_XSCALE) THEN
  ASM_SIMP_TAC[BEAL_LM_RED; group_homomorphism; SUBSET; FORALL_IN_IMAGE;
               BEAL_PROF_SHAPE_XGROUP] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`S:beal_shape`; `beal_lm_bose_impl_stage (Lm:beal_lm) i`;
    `beal_lm_r (Lm:beal_lm) i`; `beal_lm_pi (Lm:beal_lm) i`;
    `beal_lm_bose_impl_approx_stage (Lm:beal_lm) i u`;
    `beal_lm_bose_impl_select (Lm:beal_lm) i S x`]
   BEAL_PROF_SHAPE_MAP_SCALE) THEN
  ASM_SIMP_TAC[BEAL_LM_BOSE_IMPL_STAGE; BEAL_LM_BOSE_IMPL_APPROX_STAGE;
               BEAL_LM_BOSE_IMPL_PI_APPROX_STAGE;
               BEAL_BOSE_WEIGHTED_POWERS_SCALE_IN]);;

(* a conjunct of beal_lm_query_laws *)
let BEAL_LM_BOSE_IMPL_PULL_QUERY_SCALE = prove
 (`!p (Lm:beal_lm) si S a c s k u.
        beal_lm_local_model p Lm /\
        &0 <= s /\
        u IN beal_lm_o Lm /\
        beal_cone_pm_av (beal_lm_pm Lm) u = exp(--k)
        ==> beal_pc_probe_pull (beal_lm_series Lm) si
              (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
              (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
              (beal_lm_query Lm si S a c s) a
              (\i. beal_prof_shape_xscale S (beal_lm_r Lm i) (beal_lm_red Lm i u)) =
            beal_lm_query Lm si S a c (s + k)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_LM_BOSE_IMPL_SETTING) THEN
  FIRST_ASSUM(ASSUME_TAC o SPECL [`si:beal_sector`; `S:beal_shape`] o
    MATCH_MP BEAL_BOSE_LAWS_SUPPORT_ENVS) THEN
  SUBGOAL_THEN `&0 <= k` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `u:B`] BEAL_LM_AV_LE_ONE) THEN
    ASM_REWRITE_TAC[GSYM REAL_EXP_0; REAL_EXP_MONO_LE] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= s + k` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(u:B) IN ring_carrier (beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm)))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[BEAL_LM_O_SUBRING; subring_of; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `u:B`] BEAL_LM_EVENTUALLY_MEM_S) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  (* shift the floor to the origin; then the tests *)
  MATCH_MP_TAC BEAL_LM_BOSE_IMPL_EQ_OF_SHIFT THEN
  MAP_EVERY EXISTS_TAC
   [`beal_lm_series (Lm:beal_lm)`; `si:beal_sector`;
    `\i:(B)beal_lm_iota. beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) i)`;
    `--a:real^2`] THEN
  ASM_SIMP_TAC[BEAL_PC_PROBE_PULL; BEAL_PC_PROBE_SHIFT_PULL;
               BEAL_BOSE_FLOOR_SHIFT_QUERY_NEG; VECTOR_ADD_RINV;
               BEAL_PROF_SHAPE_XSCALE; BEAL_LM_RED] THEN
  MATCH_MP_TAC BEAL_LM_BOSE_IMPL_EQ_OF_TEST THEN
  MAP_EVERY EXISTS_TAC
   [`beal_lm_series (Lm:beal_lm)`; `si:beal_sector`;
    `\i:(B)beal_lm_iota. beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) i)`] THEN
  ASM_SIMP_TAC[BEAL_PC_PROBE_PULL; BEAL_PC_PROBE_TAP_LE_PULL;
               BEAL_LM_BOSE_IMPL_TAP_LE_QUERY; BEAL_LM_BOSE_IMPL_TEST_PULL;
               BEAL_PROF_SHAPE_XSCALE; BEAL_LM_RED] THEN
  REWRITE_TAC[BEAL_BOSE_LAWS_SUPPORT_TEST; BEAL_PROF_SHAPE_XGROUP] THEN
  (* the two readings are realized by weighted legs that agree eventually *)
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `S:beal_shape`;
    `c + --a:real^2`; `s:real`; `beal_cone_pm_scl (beal_lm_pm (Lm:beal_lm)) s`;
    `\i:(B)beal_lm_iota.
        beal_cone_env_atom si (beal_prof_shape_x S (beal_lm_r (Lm:beal_lm) i))`;
    `\i:(B)beal_lm_iota.
        beal_prof_shape_xscale S (beal_lm_r (Lm:beal_lm) i)
          (beal_lm_red Lm i u)`;
    `\(i:(B)beal_lm_iota) (z:idx).
        beal_prof_shape_scale S (beal_lm_bose_impl_stage (Lm:beal_lm) i)
          (beal_lm_bose_impl_approx_stage Lm i u)
          (beal_lm_bose_impl_select Lm i S z)`]
   BEAL_LM_BOSE_IMPL_REALIZES_WEIGHTED) THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `S:beal_shape`;
    `c + --a:real^2`; `s + k:real`;
    `ring_mul (beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm)))
       (beal_cone_pm_scl (beal_lm_pm Lm) s) u`;
    `\i:(B)beal_lm_iota.
        beal_cone_env_atom si (beal_prof_shape_x S (beal_lm_r (Lm:beal_lm) i))`;
    `\(i:(B)beal_lm_iota) (x:idx). x`]
   BEAL_LM_BOSE_IMPL_REALIZES_SELECT) THEN
  ASM_SIMP_TAC[RING_MUL; BEAL_CONE_ENV_ATOM; BEAL_LM_BOSE_IMPL_ETYPE;
               BEAL_LM_BOSE_IMPL_SCALE_SELECT; ETA_AX] THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[BEAL_LM_BOSE_IMPL_SCORE_MUL]; DISCH_THEN(LABEL_TAC "rk")] THEN
  ANTS_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT]
      EVENTUALLY_MONO)) THEN
    ASM_SIMP_TAC[BEAL_LM_BOSE_IMPL_SCALE_SELECT];
    DISCH_THEN(LABEL_TAC "rs")] THEN
  USE_THEN "rs" (fun rs -> USE_THEN "rk" (fun rk ->
    MATCH_MP_TAC(MATCH_MP BEAL_BOSE_SHEARS_EQ_OF_REALIZES (CONJ rs rk)))) THEN
  ASM_SIMP_TAC[BEAL_LM_SERIES_CLAUSES; BEAL_CONE_ENV_ATOM; BEAL_PC_PROBE_READ;
               BEAL_PROF_SHAPE_XGROUP; BEAL_LM_BOSE_IMPL_SCALE_SELECT] THEN
  FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT]
    EVENTUALLY_MONO)) THEN
  ASM_SIMP_TAC[BEAL_LM_BOSE_IMPL_APPROX_STAGE_VAL;
               BEAL_LM_BOSE_IMPL_WEIGHTED_SCALE; ETA_AX]);;

(* a unary map on the carriers and on the chosen lifts: typing, and the      *)
(* value of the lift under the reduction                                     *)
let BEAL_LM_BOSE_IMPL_UNARY_SELECT = prove
 (`!p (Lm:beal_lm) i S S' (m:num) (n:num) g x.
        beal_lm_local_model p Lm /\ beal_prof_shape_unary m n S S' g /\
        x IN beal_prof_shape_x S (beal_lm_r Lm i)
        ==> beal_prof_shape_unary_xf S S' g (beal_lm_r Lm i) x IN
            beal_prof_shape_x S' (beal_lm_r Lm i) /\
            beal_prof_shape_unary_f g (beal_lm_bose_impl_stage Lm i)
              (beal_lm_bose_impl_select Lm i S x) IN
            group_carrier
              (beal_prof_shape_group S' (beal_lm_bose_impl_stage Lm i)) /\
            beal_prof_shape_map S' (beal_lm_pi Lm i)
              (beal_prof_shape_unary_f g (beal_lm_bose_impl_stage Lm i)
                 (beal_lm_bose_impl_select Lm i S x)) =
            beal_prof_shape_vec S' (beal_lm_r Lm i)
              (beal_prof_shape_unary_xf S S' g (beal_lm_r Lm i) x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_LM_BOSE_IMPL_SETTING) THEN
  FIRST_ASSUM(MP_TAC o SPEC `beal_lm_r (Lm:beal_lm) i` o
    MATCH_MP BEAL_PROF_SHAPE_UNARY_XF) THEN
  ASM_SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
               BEAL_PROF_SHAPE_XGROUP] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`m:num`; `n:num`; `S:beal_shape`; `S':beal_shape`; `g:beal_shape_unary`;
    `beal_lm_bose_impl_stage (Lm:beal_lm) i`; `beal_lm_r (Lm:beal_lm) i`;
    `beal_lm_pi (Lm:beal_lm) i`; `beal_lm_bose_impl_select (Lm:beal_lm) i S x`]
   BEAL_PROF_SHAPE_UNARY_MAP_F) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
  MATCH_MP_TAC BEAL_BOSE_WEIGHTED_POWERS_UNARY_IN THEN
  MAP_EVERY EXISTS_TAC [`m:num`; `n:num`; `S:beal_shape`] THEN ASM_SIMP_TAC[]);;

let BEAL_LM_BOSE_IMPL_REALIZES_UNARY = prove
 (`!p (Lm:beal_lm) si S S' c s (m:num) (n:num) g.
        beal_lm_local_model p Lm /\ beal_prof_shape_unary m n S S' g /\ &0 <= s
        ==> beal_pc_read_realizes (beal_lm_series Lm)
              (\i. beal_cone_env_atom si (group_carrier (beal_prof_shape_xgroup S (beal_lm_r Lm i))))
              (beal_lm_bose_impl_test (beal_lm_series Lm) si
                 (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                 (beal_pc_probe_pull (beal_lm_series Lm) si
                    (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                    (\i. beal_prof_shape_xgroup S' (beal_lm_r Lm i))
                    (beal_lm_query Lm si S' (vec 0) c (&n * s)) (vec 0)
                    (\i. beal_prof_shape_unary_xf S S' g (beal_lm_r Lm i))))
              (\i. beal_cone_leg_at_site (beal_lm_pm Lm)
                     (beal_prof_shape_x S (beal_lm_r Lm i))
                     (beal_lm_bose_impl_weighted Lm
                        (beal_prof_shape_x S (beal_lm_r Lm i)) S'
                        (ring_pow (beal_cone_pm_ring (beal_lm_pm Lm)) (beal_cone_pm_scl (beal_lm_pm Lm) s) n)
                        (\x. beal_prof_shape_unary_f g (beal_lm_bose_impl_stage Lm i)
                               (beal_lm_bose_impl_select Lm i S x)))
                     c)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_LM_BOSE_IMPL_SETTING) THEN
  FIRST_ASSUM(ASSUME_TAC o SPECL [`si:beal_sector`; `S:beal_shape`] o
    MATCH_MP BEAL_BOSE_LAWS_SUPPORT_ENVS) THEN
  SUBGOAL_THEN `&0 <= &n * s` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_MUL; REAL_POS]; ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_LM_BOSE_IMPL_TEST_PULL; BEAL_PROF_SHAPE_UNARY_XF;
               BEAL_PROF_SHAPE_XGROUP] THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `S':beal_shape`;
    `c:real^2`; `&n * s:real`;
    `ring_pow (beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm)))
       (beal_cone_pm_scl (beal_lm_pm Lm) s) n`;
    `\i:(B)beal_lm_iota.
        beal_cone_env_atom si (beal_prof_shape_x S (beal_lm_r (Lm:beal_lm) i))`;
    `\i:(B)beal_lm_iota.
        beal_prof_shape_unary_xf S S' g (beal_lm_r (Lm:beal_lm) i)`;
    `\(i:(B)beal_lm_iota) (z:idx).
        beal_prof_shape_unary_f g (beal_lm_bose_impl_stage (Lm:beal_lm) i)
          (beal_lm_bose_impl_select Lm i S z)`]
   BEAL_LM_BOSE_IMPL_REALIZES_WEIGHTED) THEN
  ASM_SIMP_TAC[RING_POW; BEAL_CONE_ENV_ATOM; BEAL_LM_BOSE_IMPL_ETYPE;
               BEAL_LM_BOSE_IMPL_UNARY_SELECT; ALWAYS_EVENTUALLY] THEN
  DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC BEAL_LM_BOSE_IMPL_SCORE_POW THEN
  EXISTS_TAC `p:num` THEN ASM_SIMP_TAC[]);;

(* a conjunct of beal_lm_query_laws *)
let BEAL_LM_BOSE_IMPL_PULL_QUERY_UNARY_LE = prove
 (`!p (Lm:beal_lm) si S S' a c s (m:num) (n:num) g.
        beal_lm_local_model p Lm /\
        beal_prof_shape_unary m n S S' g /\
        &0 <= s
        ==> beal_pc_probe_le
              (beal_pc_probe_pull (beal_lm_series Lm) si
                 (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                 (\i. beal_prof_shape_xgroup S' (beal_lm_r Lm i))
                 (beal_lm_query Lm si S' a c (&n * s)) a
                 (\i. beal_prof_shape_unary_xf S S' g (beal_lm_r Lm i)))
              (beal_lm_query Lm si S a c (&m * s))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_LM_BOSE_IMPL_SETTING) THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `S:beal_shape`; `S':beal_shape`;
    `a:real^2`; `c:real^2`; `s:real`; `m:num`; `n:num`; `g:beal_shape_unary`]
   BEAL_BOSE_LAWS_SUPPORT_UNARY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MATCH_MP_TAC (STRIP_ASSUME_TAC o CONJUNCT2)) THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `S:beal_shape`; `S':beal_shape`;
    `c + --a:real^2`; `s:real`; `m:num`; `n:num`; `g:beal_shape_unary`]
   BEAL_LM_BOSE_IMPL_REALIZES_UNARY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun ru -> FIRST_ASSUM(fun rq ->
    MATCH_MP_TAC(MATCH_MP BEAL_BOSE_SHEARS_LE_OF_REALIZES (CONJ ru rq)))) THEN
  ASM_SIMP_TAC[BEAL_LM_SERIES_CLAUSES; BEAL_CONE_ENV_ATOM;
               BEAL_PROF_SHAPE_XGROUP] THEN
  MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `i:(B)beal_lm_iota` THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC BEAL_CONE_LEG_AT_SITE_MONO THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC BEAL_LM_BOSE_IMPL_WEIGHTED_UNARY_LE THEN
  EXISTS_TAC `p:num` THEN ASM_SIMP_TAC[]);;

(* a conjunct of beal_lm_query_laws *)
let BEAL_LM_BOSE_IMPL_PULL_QUERY_UNARY = prove
 (`!p (Lm:beal_lm) si S S' a c s (m:num) (n:num) g.
        beal_lm_local_model p Lm /\
        beal_prof_shape_unary m n S S' g /\
        beal_prof_shape_unary_reflects (:B) m n S S' g /\
        &0 <= s
        ==> beal_pc_probe_pull (beal_lm_series Lm) si
              (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
              (\i. beal_prof_shape_xgroup S' (beal_lm_r Lm i))
              (beal_lm_query Lm si S' a c (&n * s)) a
              (\i. beal_prof_shape_unary_xf S S' g (beal_lm_r Lm i)) =
            beal_lm_query Lm si S a c (&m * s)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_PC_PROBE_LE_ANTISYM THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_LM_BOSE_IMPL_PULL_QUERY_UNARY_LE THEN
    EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_LM_BOSE_IMPL_SETTING) THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `S:beal_shape`; `S':beal_shape`;
    `a:real^2`; `c:real^2`; `s:real`; `m:num`; `n:num`; `g:beal_shape_unary`]
   BEAL_BOSE_LAWS_SUPPORT_UNARY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MATCH_MP_TAC STRIP_ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `S:beal_shape`; `S':beal_shape`;
    `c + --a:real^2`; `s:real`; `m:num`; `n:num`; `g:beal_shape_unary`]
   BEAL_LM_BOSE_IMPL_REALIZES_UNARY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun ru -> FIRST_ASSUM(fun rq ->
    MATCH_MP_TAC(MATCH_MP BEAL_BOSE_SHEARS_LE_OF_REALIZES (CONJ rq ru)))) THEN
  ASM_SIMP_TAC[BEAL_LM_SERIES_CLAUSES; BEAL_CONE_ENV_ATOM;
               BEAL_PROF_SHAPE_XGROUP] THEN
  MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `i:(B)beal_lm_iota` THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC BEAL_CONE_LEG_AT_SITE_MONO THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC BEAL_LM_BOSE_IMPL_LE_WEIGHTED_UNARY THEN
  EXISTS_TAC `p:num` THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Bilinear maps of shapes.                                                  *)
(* ------------------------------------------------------------------------- *)

(* a bilinear map on the carriers and on the chosen lifts: typing, and the   *)
(* value of the lift under the reduction                                     *)
let BEAL_LM_BOSE_IMPL_BILIN_SELECT = prove
 (`!p (Lm:beal_lm) i S S' S'' g x y.
        beal_lm_local_model p Lm /\ beal_prof_shape_bilin S S' S'' g /\
        x IN beal_prof_shape_x S (beal_lm_r Lm i) /\
        y IN beal_prof_shape_x S' (beal_lm_r Lm i)
        ==> beal_prof_shape_bilin_xf S S' S'' g (beal_lm_r Lm i) x y IN
            beal_prof_shape_x S'' (beal_lm_r Lm i) /\
            beal_prof_shape_bilin_f g (beal_lm_bose_impl_stage Lm i)
              (beal_lm_bose_impl_select Lm i S x)
              (beal_lm_bose_impl_select Lm i S' y) IN
            group_carrier
              (beal_prof_shape_group S'' (beal_lm_bose_impl_stage Lm i)) /\
            beal_prof_shape_map S'' (beal_lm_pi Lm i)
              (beal_prof_shape_bilin_f g (beal_lm_bose_impl_stage Lm i)
                 (beal_lm_bose_impl_select Lm i S x)
                 (beal_lm_bose_impl_select Lm i S' y)) =
            beal_prof_shape_vec S'' (beal_lm_r Lm i)
              (beal_prof_shape_bilin_xf S S' S'' g (beal_lm_r Lm i) x y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_LM_BOSE_IMPL_SETTING) THEN
  FIRST_ASSUM(MP_TAC o SPEC `beal_lm_r (Lm:beal_lm) i` o
    MATCH_MP BEAL_PROF_SHAPE_BILIN_XF) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o SPEC `x:idx`) (MP_TAC o CONJUNCT2)) THEN
  ASM_SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
               BEAL_PROF_SHAPE_XGROUP] THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL
   [`S:beal_shape`; `S':beal_shape`; `S'':beal_shape`; `g:beal_shape_bilin`;
    `beal_lm_bose_impl_stage (Lm:beal_lm) i`; `beal_lm_r (Lm:beal_lm) i`;
    `beal_lm_pi (Lm:beal_lm) i`; `beal_lm_bose_impl_select (Lm:beal_lm) i S x`;
    `beal_lm_bose_impl_select (Lm:beal_lm) i S' y`]
   BEAL_PROF_SHAPE_BILIN_MAP_F) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
  MATCH_MP_TAC BEAL_BOSE_WEIGHTED_POWERS_BILIN_IN THEN
  MAP_EVERY EXISTS_TAC [`S:beal_shape`; `S':beal_shape`] THEN ASM_SIMP_TAC[]);;

(* readings on the fresh letter of the pairs *)
let BEAL_LM_BOSE_IMPL_READ_BILIN = prove
 (`!p (Lm:beal_lm) si S S' S'' c s t g.
        beal_lm_local_model p Lm /\ beal_prof_shape_bilin S S' S'' g /\ &0 <= s /\ &0 <= t
        ==> beal_pc_read_le
              (beal_pc_probe_read (beal_lm_series Lm) si
                 (\i. beal_prof_shape_xgroup S'' (beal_lm_r Lm i))
                 (\i. beal_cone_env_atom si
                        (ixprod (beal_prof_shape_x S (beal_lm_r Lm i))
                                (beal_prof_shape_x S' (beal_lm_r Lm i))))
                 (beal_lm_query Lm si S'' (vec 0) c (s + t))
                 (\i z. beal_prof_shape_bilin_xf S S' S'' g (beal_lm_r Lm i)
                          (ixfst z) (ixsnd z)))
              (beal_pc_read_sup
                 (beal_pc_probe_read (beal_lm_series Lm) si
                    (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                    (\i. beal_cone_env_atom si
                        (ixprod (beal_prof_shape_x S (beal_lm_r Lm i))
                                (beal_prof_shape_x S' (beal_lm_r Lm i))))
                    (beal_lm_query Lm si S (vec 0) c s) (\i. ixfst))
                 (beal_pc_probe_read (beal_lm_series Lm) si
                    (\i. beal_prof_shape_xgroup S' (beal_lm_r Lm i))
                    (\i. beal_cone_env_atom si
                        (ixprod (beal_prof_shape_x S (beal_lm_r Lm i))
                                (beal_prof_shape_x S' (beal_lm_r Lm i))))
                    (beal_lm_query Lm si S' (vec 0) c t) (\i. ixsnd)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_LM_BOSE_IMPL_SETTING) THEN
  SUBGOAL_THEN `&0 <= s + t` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i:(B)beal_lm_iota.
        FINITE (ixprod (beal_prof_shape_x S (beal_lm_r (Lm:beal_lm) i))
                       (beal_prof_shape_x S' (beal_lm_r Lm i))) /\
        ~(ixprod (beal_prof_shape_x S (beal_lm_r Lm i))
                 (beal_prof_shape_x S' (beal_lm_r Lm i)) = {}) /\
        (!z. z IN ixprod (beal_prof_shape_x S (beal_lm_r Lm i))
                         (beal_prof_shape_x S' (beal_lm_r Lm i))
             ==> ixfst z IN beal_prof_shape_x S (beal_lm_r Lm i) /\
                 ixsnd z IN beal_prof_shape_x S' (beal_lm_r Lm i))`
  MP_TAC THENL
   [ASM_SIMP_TAC[TR_BASIC_FINITE_IXPROD; TR_BASIC_IXPROD_EQ_EMPTY;
                 BEAL_PROF_SHAPE_X_NONEMPTY] THEN
    MESON_TAC[TR_BASIC_IXPROD_FST_SND];
    ALL_TAC] THEN
  (* the fresh letter of the pairs, and the three realizations *)
  ABBREV_TAC
   `E (i:(B)beal_lm_iota) =
      ixprod (beal_prof_shape_x S (beal_lm_r (Lm:beal_lm) i))
             (beal_prof_shape_x S' (beal_lm_r Lm i))` THEN
  REWRITE_TAC[FORALL_AND_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `S'':beal_shape`;
    `c:real^2`; `s + t:real`;
    `ring_mul (beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm)))
       (beal_cone_pm_scl (beal_lm_pm Lm) s) (beal_cone_pm_scl (beal_lm_pm Lm) t)`;
    `\i:(B)beal_lm_iota. beal_cone_env_atom si (E i)`;
    `\(i:(B)beal_lm_iota) (z:idx).
        beal_prof_shape_bilin_xf S S' S'' g (beal_lm_r (Lm:beal_lm) i)
          (ixfst z) (ixsnd z)`;
    `\(i:(B)beal_lm_iota) (z:idx).
        beal_prof_shape_bilin_f g (beal_lm_bose_impl_stage (Lm:beal_lm) i)
          (beal_lm_bose_impl_select Lm i S (ixfst z))
          (beal_lm_bose_impl_select Lm i S' (ixsnd z))`]
   BEAL_LM_BOSE_IMPL_REALIZES_WEIGHTED) THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `S:beal_shape`;
    `c:real^2`; `s:real`; `beal_cone_pm_scl (beal_lm_pm (Lm:beal_lm)) s`;
    `\i:(B)beal_lm_iota. beal_cone_env_atom si (E i)`;
    `\i:(B)beal_lm_iota. ixfst`]
   BEAL_LM_BOSE_IMPL_REALIZES_SELECT) THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `S':beal_shape`;
    `c:real^2`; `t:real`; `beal_cone_pm_scl (beal_lm_pm (Lm:beal_lm)) t`;
    `\i:(B)beal_lm_iota. beal_cone_env_atom si (E i)`;
    `\i:(B)beal_lm_iota. ixsnd`]
   BEAL_LM_BOSE_IMPL_REALIZES_SELECT) THEN
  ASM_SIMP_TAC[BEAL_CONE_ENV_ATOM; BEAL_LM_BOSE_IMPL_ETYPE; BEAL_PC_ENVS_ATOM;
               RING_MUL; BEAL_LM_BOSE_IMPL_BILIN_SELECT; ALWAYS_EVENTUALLY] THEN
  DISCH_THEN(LABEL_TAC "rt") THEN DISCH_THEN(LABEL_TAC "rs") THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[BEAL_LM_BOSE_IMPL_SCORE_MUL]; DISCH_THEN(LABEL_TAC "rst")] THEN
  USE_THEN "rs" (fun rs -> USE_THEN "rt" (fun rt ->
    MP_TAC(MATCH_MP BEAL_BOSE_SHEARS_SUP_OF_REALIZES (CONJ rs rt)))) THEN
  ASM_SIMP_TAC[BEAL_LM_SERIES_CLAUSES; BEAL_CONE_ENV_ATOM; BEAL_PC_PROBE_READ;
               BEAL_PC_ENVS_ATOM; BEAL_PROF_SHAPE_XGROUP] THEN
  DISCH_THEN(fun rsup -> USE_THEN "rst" (fun rst ->
    MATCH_MP_TAC(MATCH_MP BEAL_BOSE_SHEARS_LE_OF_REALIZES (CONJ rst rsup)))) THEN
  ASM_SIMP_TAC[BEAL_LM_SERIES_CLAUSES; BEAL_CONE_ENV_ATOM; BEAL_PC_PROBE_READ;
               BEAL_PC_ENVS_ATOM; BEAL_PROF_SHAPE_XGROUP; BEAL_PC_READ_SUP;
               BEAL_LM_BOSE_IMPL_BILIN_SELECT; BEAL_CONE_LEG_AT_SITE;
               BEAL_CONE_LEG_ADD; GSYM BEAL_CONE_LEG_AT_SITE_ADD] THEN
  MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `i:(B)beal_lm_iota` THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC BEAL_CONE_LEG_AT_SITE_MONO THEN
  ASM_SIMP_TAC[BEAL_CONE_LEG_ADD] THEN
  MATCH_MP_TAC BEAL_LM_BOSE_IMPL_WEIGHTED_BILIN_LE THEN
  EXISTS_TAC `p:num` THEN ASM_SIMP_TAC[]);;

(* a value that a world has in a query with floor at the origin: the world,  *)
(* the typing of the value, and the tap at the origin                        *)
let BEAL_LM_BOSE_IMPL_HAS_QUERY_ZERO = prove
 (`!p (Lm:beal_lm) W si S c s x.
        beal_lm_local_model p Lm /\ &0 <= s /\
        beal_pc_world_has W (beal_lm_query Lm si S (vec 0) c s) x
        ==> beal_pc_world (beal_lm_series Lm) W /\
            (!i w. x i w IN beal_prof_shape_x S (beal_lm_r Lm i)) /\
            beal_pc_world_typed (beal_lm_series Lm) W si x /\
            beal_pc_world_at (beal_lm_series Lm) W (vec 0) x`,
  REWRITE_TAC[beal_pc_world_has] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_LM_BOSE_IMPL_SETTING) THEN
  MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `S:beal_shape`;
                 `c:real^2`; `s:real`] BEAL_LM_BOSE_IMPL_TAP_ZERO_LE) THEN
  ASM_REWRITE_TAC[beal_pc_probe_le] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`W:(B,(B)beal_lm_iota)beal_pc_world`; `x:beal_lm_value`]) THEN
  ASM_SIMP_TAC[BEAL_BOSE_FLOOR_TAP_ZERO; BEAL_PROF_SHAPE_XGROUP; beal_pc_val] THEN
  ASM_SIMP_TAC[IMP_CONJ; BEAL_PC_WORLD_ASSIGNS_ATOM; beal_pc_val]);;

(* a conjunct of beal_lm_query_laws *)
let BEAL_LM_BOSE_IMPL_HAS_QUERY_BILIN = prove
 (`!p (Lm:beal_lm) W si S S' S'' a c s t x y g.
        beal_lm_local_model p Lm /\
        beal_prof_shape_bilin S S' S'' g /\
        &0 <= s /\
        &0 <= t /\
        beal_pc_world_has W (beal_lm_query Lm si S a c s) x /\
        beal_pc_world_has W (beal_lm_query Lm si S' a c t) y
        ==> beal_pc_world_has W (beal_lm_query Lm si S'' a c (s + t))
              (\i z. beal_prof_shape_bilin_xf S S' S'' g (beal_lm_r Lm i)
                       (x i z) (y i z))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPLICATE_TAC 4 DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_LM_BOSE_IMPL_SETTING) THEN
  SUBGOAL_THEN `&0 <= s + t` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  (* the floor is moved to the origin: the world and the two values *)
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `W:(B,(B)beal_lm_iota)beal_pc_world`;
    `si:beal_sector`] BEAL_LM_BOSE_IMPL_HAS_SHIFT_QUERY) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
  ABBREV_TAC
   `W' = beal_pc_world_shift (W:(B,(B)beal_lm_iota)beal_pc_world) (--a)` THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `W':(B,(B)beal_lm_iota)beal_pc_world`;
    `si:beal_sector`; `S:beal_shape`; `c + --a:real^2`; `s:real`;
    `x:beal_lm_value`] BEAL_LM_BOSE_IMPL_HAS_QUERY_ZERO) THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `W':(B,(B)beal_lm_iota)beal_pc_world`;
    `si:beal_sector`; `S':beal_shape`; `c + --a:real^2`; `t:real`;
    `y:beal_lm_value`] BEAL_LM_BOSE_IMPL_HAS_QUERY_ZERO) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  (* the fresh letter of the pairs *)
  SUBGOAL_THEN
   `!i:(B)beal_lm_iota.
        FINITE (ixprod (beal_prof_shape_x S (beal_lm_r (Lm:beal_lm) i))
                       (beal_prof_shape_x S' (beal_lm_r Lm i))) /\
        ~(ixprod (beal_prof_shape_x S (beal_lm_r Lm i))
                 (beal_prof_shape_x S' (beal_lm_r Lm i)) = {}) /\
        (!u v. ixpair u v IN ixprod (beal_prof_shape_x S (beal_lm_r Lm i))
                                    (beal_prof_shape_x S' (beal_lm_r Lm i)) <=>
               u IN beal_prof_shape_x S (beal_lm_r Lm i) /\
               v IN beal_prof_shape_x S' (beal_lm_r Lm i)) /\
        (!z. z IN ixprod (beal_prof_shape_x S (beal_lm_r Lm i))
                         (beal_prof_shape_x S' (beal_lm_r Lm i))
             ==> ixfst z IN beal_prof_shape_x S (beal_lm_r Lm i) /\
                 ixsnd z IN beal_prof_shape_x S' (beal_lm_r Lm i))`
  MP_TAC THENL
   [ASM_SIMP_TAC[TR_BASIC_FINITE_IXPROD; TR_BASIC_IXPROD_EQ_EMPTY;
                 BEAL_PROF_SHAPE_X_NONEMPTY; TR_BASIC_IXPAIR_IN_IXPROD] THEN
    MESON_TAC[TR_BASIC_IXPROD_FST_SND];
    ALL_TAC] THEN
  ABBREV_TAC
   `E (i:(B)beal_lm_iota) =
      ixprod (beal_prof_shape_x S (beal_lm_r (Lm:beal_lm) i))
             (beal_prof_shape_x S' (beal_lm_r Lm i))` THEN
  REWRITE_TAC[FORALL_AND_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_pc_world_assigns (beal_lm_series (Lm:beal_lm)) W'
      (\i. beal_cone_env_atom si (E i))
      (\(i:(B)beal_lm_iota) (w:(B,(B)beal_lm_iota)beal_pc_samples).
          ixpair (x i w) (y i w))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_PC_WORLD_ASSIGNS_ATOM; beal_pc_val;
                 BEAL_PC_WORLD_TYPED_MAP2; BEAL_PC_WORLD_AT_MAP2];
    ALL_TAC] THEN
  (* what the world sees in the three readings of BEAL_LM_BOSE_IMPL_READ_BILIN *)
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `S:beal_shape`; `S':beal_shape`;
    `S'':beal_shape`; `c + --a:real^2`; `s:real`; `t:real`;
    `g:beal_shape_bilin`] BEAL_LM_BOSE_IMPL_READ_BILIN) THEN
  ASM_REWRITE_TAC[BEAL_PC_READ_LE_IFF] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`W':(B,(B)beal_lm_iota)beal_pc_world`;
    `\(i:(B)beal_lm_iota) (w:(B,(B)beal_lm_iota)beal_pc_samples).
        ixpair ((x:beal_lm_value)
                  i w) (y i w)`]) THEN
  ASM_SIMP_TAC[BEAL_PC_WORLD_SEES_SUP; BEAL_PC_WORLD_SEES_READ;
               BEAL_LM_SERIES_CLAUSES; BEAL_CONE_ENV_ATOM;
               BEAL_PROF_SHAPE_XGROUP; BEAL_LM_BOSE_IMPL_ETYPE;
               BEAL_PC_ENVS_ATOM; beal_pc_val; BEAL_LM_BOSE_IMPL_BILIN_SELECT;
               TR_BASIC_IXPAIR; ETA_AX]);;

(* ------------------------------------------------------------------------- *)
(* The scalar query: realization by the chosen lifts, interpolation, the     *)
(* Vandermonde rescue.                                                       *)
(* ------------------------------------------------------------------------- *)

(* for every x: the coordinate 0 of the vector *)
let BEAL_LM_BOSE_IMPL_SELECT_ID = prove
 (`!(Lm:beal_lm) i x.
        beal_lm_bose_impl_select Lm i Beal_shape_id x 0 = beal_lm_lift Lm i x`,
  REWRITE_TAC[beal_lm_bose_impl_select; beal_prof_shape_mk;
              beal_prof_shape_dim; beal_prof_shape_vec] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let BEAL_LM_BOSE_IMPL_REALIZES_ASK_LIFT = prove
 (`!p (Lm:beal_lm) si c s A f.
        beal_lm_local_model p Lm /\ &0 <= s /\ beal_pc_envs A /\
        (!i z. z IN (beal_cone_env_carrier (A i)) ==> f i z IN ring_carrier (beal_lm_r Lm i)) /\
        eventually (\i. beal_cone_env_typed (A i) si (f i)) beal_lm_u
        ==> beal_pc_read_realizes (beal_lm_series Lm) A
              (beal_pc_probe_read (beal_lm_series Lm) si
                 (\i. ring_additive_group (beal_lm_r Lm i)) A
                 (beal_lm_ask Lm si (vec 0) c s) f)
              (\i. beal_cone_leg_at_site (beal_lm_pm Lm) (beal_cone_env_carrier (A i))
                     (beal_cone_leg_power (beal_lm_pm Lm) (beal_cone_env_carrier (A i))
                        (\z. ring_mul (beal_cone_pm_ring (beal_lm_pm Lm))
                               (beal_cone_pm_scl (beal_lm_pm Lm) s)
                               (beal_lm_lift Lm i (f i z))))
                     c)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_LM_BOSE_IMPL_SETTING) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[FORALL_AND_THM] o
    GEN_REWRITE_RULE I [beal_pc_envs]) THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `Beal_shape_id`; `c:real^2`;
    `s:real`; `beal_cone_pm_scl (beal_lm_pm (Lm:beal_lm)) s`;
    `A:(B)beal_lm_iota->beal_env`; `f:(B)beal_lm_iota->idx->idx`]
   BEAL_LM_BOSE_IMPL_REALIZES_SELECT) THEN
  ASM_SIMP_TAC[BEAL_LM_ASK_GROUPS_EQ; GSYM beal_lm_ask;
               BEAL_LM_BOSE_IMPL_WEIGHTED_ID; BEAL_LM_BOSE_IMPL_SELECT_ID]);;

let BEAL_LM_BOSE_IMPL_MIX_NONNEG = prove
 (`!s s' t. &0 <= s /\ &0 <= s' /\ &0 <= t /\ t <= &1
            ==> &0 <= (&1 - t) * s + t * s'`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC THEN
  MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

let BEAL_LM_BOSE_IMPL_INTERP_ASK = prove
 (`!p (Lm:beal_lm) si c d s s' t A f.
        beal_lm_local_model p Lm /\ &0 <= s /\ &0 <= s' /\ &0 <= t /\ t <= &1 /\ beal_pc_envs A /\
        (!i z. z IN (beal_cone_env_carrier (A i)) ==> f i z IN ring_carrier (beal_lm_r Lm i)) /\
        eventually (\i. beal_cone_env_typed (A i) si (f i)) beal_lm_u
        ==> beal_pc_read_interp (beal_lm_series Lm) A t
              (beal_pc_probe_read (beal_lm_series Lm) si
                 (\i. ring_additive_group (beal_lm_r Lm i)) A
                 (beal_lm_ask Lm si (vec 0) c s) f)
              (beal_pc_probe_read (beal_lm_series Lm) si
                 (\i. ring_additive_group (beal_lm_r Lm i)) A
                 (beal_lm_ask Lm si (vec 0) d s') f)
              (beal_pc_probe_read (beal_lm_series Lm) si
                 (\i. ring_additive_group (beal_lm_r Lm i)) A
                 (beal_lm_ask Lm si (vec 0) ((&1 - t) % c + t % d)
                              ((&1 - t) * s + t * s')) f)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_LM_BOSE_IMPL_SETTING) THEN
  SUBGOAL_THEN `&0 <= (&1 - t) * s + t * s'` ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_LM_BOSE_IMPL_MIX_NONNEG]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[FORALL_AND_THM] o
    GEN_REWRITE_RULE I [beal_pc_envs]) THEN
  (* the three readings of the goal are realized (the chosen lifts) *)
  W(fun (asl,w) -> MAP_EVERY
     (MP_TAC o PART_MATCH (rand o rator o rand)
        (ISPEC `p:num` BEAL_LM_BOSE_IMPL_REALIZES_ASK_LIFT))
     [rand w; rand(rator w); rand(rator(rator w))]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun r -> DISCH_THEN(fun r' -> DISCH_THEN(fun rm ->
    MATCH_MP_TAC(MATCH_MP BEAL_BOSE_SHEARS_INTERP_OF_REALIZES
      (CONJ r (CONJ r' rm)))))) THEN
  ASM_SIMP_TAC[BEAL_LM_SERIES_CLAUSES; BEAL_PC_PROBE_READ; BEAL_LM_ASK;
               RING_ADDITIVE_GROUP; BEAL_CONE_LEG_AT_SITE;
               BEAL_CONE_LEG_POWER] THEN
  MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `i:(B)beal_lm_iota` THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC BEAL_CONE_BODY_SLIDE_POWER_SCL THEN
  SUBGOAL_THEN
   `!z:idx. z IN beal_cone_env_carrier ((A:(B)beal_lm_iota->beal_env) i)
        ==> beal_lm_lift (Lm:beal_lm) i (f i z) IN
            ring_carrier (beal_cone_pm_ring (beal_lm_pm Lm)) /\
            !r. &0 <= r
                ==> beal_cone_pm_av (beal_lm_pm Lm)
                      (beal_lm_lift Lm i (f i z)) <= exp r`
  (fun th -> ASM_SIMP_TAC[th]) THEN
  X_GEN_TAC `z:idx` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `i:(B)beal_lm_iota`;
                 `(f:(B)beal_lm_iota->idx->idx) i z`]
    BEAL_BOSE_LAWS_SUPPORT_LIFT_INT) THEN
  ASM_SIMP_TAC[BEAL_CONE_PM_MEM_INT] THEN STRIP_TAC THEN
  X_GEN_TAC `r:real` THEN MP_TAC(SPEC `r:real` REAL_EXP_LE_X) THEN
  ASM_REAL_ARITH_TAC);;

let BEAL_LM_BOSE_IMPL_INTERP_TEST = prove
 (`!p (Lm:beal_lm) si S c d s s' t.
        beal_lm_local_model p Lm /\ &0 <= s /\ &0 <= s' /\ &0 <= t /\ t <= &1
        ==> beal_pc_read_interp (beal_lm_series Lm)
              (\i. beal_cone_env_atom si (group_carrier (beal_prof_shape_xgroup S (beal_lm_r Lm i))))
              t
              (beal_lm_bose_impl_test (beal_lm_series Lm) si
                 (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                 (beal_lm_query Lm si S (vec 0) c s))
              (beal_lm_bose_impl_test (beal_lm_series Lm) si
                 (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                 (beal_lm_query Lm si S (vec 0) d s'))
              (beal_lm_bose_impl_test (beal_lm_series Lm) si
                 (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                 (beal_lm_query Lm si S (vec 0) ((&1 - t) % c + t % d)
                                ((&1 - t) * s + t * s')))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_LM_BOSE_IMPL_SETTING) THEN
  FIRST_ASSUM(ASSUME_TAC o SPECL [`si:beal_sector`; `S:beal_shape`] o
    MATCH_MP BEAL_BOSE_LAWS_SUPPORT_ENVS) THEN
  REWRITE_TAC[beal_lm_bose_impl_test; BEAL_PROF_SHAPE_XGROUP] THEN
  ASM_SIMP_TAC[BEAL_LM_BOSE_IMPL_READ_COORD; BEAL_CONE_ENV_ATOM;
               BEAL_LM_BOSE_IMPL_ETYPE; BEAL_LM_BOSE_IMPL_MIX_NONNEG] THEN
  MATCH_MP_TAC BEAL_PC_READ_INTERP_FINSET_SUP THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  CONJ_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THENL
   [ASM_SIMP_TAC[BEAL_PC_PROBE_READ; BEAL_LM_ASK; RING_ADDITIVE_GROUP;
                 BEAL_CONE_ENV_ATOM; BEAL_PROF_SHAPE_VEC_IN_CARRIER];
    SUBGOAL_THEN
     `&(beal_prof_shape_w S j) * ((&1 - t) * s + t * s') =
      (&1 - t) * (&(beal_prof_shape_w S j) * s) +
      t * (&(beal_prof_shape_w S j) * s')`
    SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC BEAL_LM_BOSE_IMPL_INTERP_ASK THEN EXISTS_TAC `p:num` THEN
    ASM_SIMP_TAC[REAL_LE_MUL; REAL_POS; BEAL_LM_BOSE_IMPL_ETYPE;
                 BEAL_CONE_ENV_ATOM; BEAL_PROF_SHAPE_VEC_IN_CARRIER]]);;

(* a conjunct of beal_lm_query_laws *)
let BEAL_LM_BOSE_IMPL_QUERY_INTERP = prove
 (`!p (Lm:beal_lm) si S a c d s s' t.
        beal_lm_local_model p Lm /\
        &0 <= s /\
        &0 <= s' /\
        &0 <= t /\
        t <= &1
        ==> beal_pc_probe_le
              (beal_lm_query Lm si S a ((&1 - t) % c + t % d)
                             ((&1 - t) * s + t * s'))
              (beal_pc_probe_sup (beal_lm_query Lm si S a c s)
                                 (beal_lm_query Lm si S a d s'))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_LM_BOSE_IMPL_SETTING) THEN
  SUBGOAL_THEN `&0 <= (&1 - t) * s + t * s'` ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_LM_BOSE_IMPL_MIX_NONNEG]; ALL_TAC] THEN
  (* shift the floor to the origin; then the tests *)
  MP_TAC(ISPECL
   [`beal_lm_series (Lm:beal_lm)`; `si:beal_sector`;
    `\i:(B)beal_lm_iota. beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) i)`;
    `beal_lm_query (Lm:beal_lm) si S a ((&1 - t) % c + t % d)
                   ((&1 - t) * s + t * s')`;
    `beal_pc_probe_sup (beal_lm_query (Lm:beal_lm) si S a c s)
                       (beal_lm_query Lm si S a d s')`;
    `--a:real^2`] BEAL_PC_PROBE_SHIFT_LE_SHIFT_IFF) THEN
  ASM_SIMP_TAC[BEAL_PC_PROBE_SUP; BEAL_PC_PROBE_SHIFT_SUP;
               BEAL_BOSE_FLOOR_SHIFT_QUERY_NEG] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `((&1 - t) % c + t % d) + --a:real^2 =
    (&1 - t) % (c + --a) + t % (d + --a)`
  SUBST1_TAC THENL [VECTOR_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC BEAL_LM_BOSE_IMPL_LE_OF_TEST THEN
  MAP_EVERY EXISTS_TAC
   [`beal_lm_series (Lm:beal_lm)`; `si:beal_sector`;
    `\i:(B)beal_lm_iota. beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) i)`] THEN
  ASM_SIMP_TAC[BEAL_PC_PROBE_SUP; BEAL_LM_BOSE_IMPL_TEST_SUP] THEN CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_PC_PROBE_LE_TRANS THEN
    EXISTS_TAC `beal_lm_query (Lm:beal_lm) si S (vec 0) (c + --a) s` THEN
    ASM_SIMP_TAC[BEAL_PC_PROBE_LE_SUP_LEFT; BEAL_LM_BOSE_IMPL_TAP_LE_QUERY];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PC_READ_INTERP_LE_SUP THEN
  MAP_EVERY EXISTS_TAC
   [`beal_lm_series (Lm:beal_lm)`;
    `\i:(B)beal_lm_iota.
        beal_cone_env_atom si
          (group_carrier (beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) i)))`;
    `t:real`] THEN
  ASM_SIMP_TAC[BEAL_LM_BOSE_IMPL_TEST; BEAL_LM_BOSE_IMPL_INTERP_TEST]);;

(* a frame inequality into a body persists into the sum of another body and  *)
(* that body                                                                 *)
let BEAL_LM_BOSE_IMPL_FRAME_LE_ADD = prove
 (`!(L:beal_pm) X b c d e.
        beal_cone_price_model L /\ beal_cone_body L X b /\
        beal_cone_body L X c /\ beal_cone_body L X d /\
        beal_cone_body_frame_le L X b c e
        ==> beal_cone_body_frame_le L X b (beal_cone_body_add L X d c) e`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_CONE_BODY_FRAME_LE_SANDWICH THEN
  MAP_EVERY EXISTS_TAC [`b:beal_body`; `c:beal_body`] THEN
  ASM_SIMP_TAC[SUBSET_REFL; BEAL_CONE_BODY_ADD] THEN
  MP_TAC(ISPECL [`L:beal_pm`; `X:idx->bool`; `c:beal_body`; `d:beal_body`]
    BEAL_CONE_BODY_LE_ADD) THEN
  MP_TAC(ISPECL [`L:beal_pm`; `X:idx->bool`; `c:beal_body`; `d:beal_body`]
    BEAL_CONE_BODY_ADD_SYM) THEN
  ASM_SIMP_TAC[]);;

(* a conjunct of beal_lm_query_laws *)
let BEAL_LM_BOSE_IMPL_UB_TAP_READ_ASK = prove
 (`!p (Lm:beal_lm) si a c s A (Y:idx->bool) f x.
        beal_lm_local_model p Lm /\
        beal_pc_envs A /\
        FINITE Y /\
        (!i z. z IN beal_cone_env_carrier (A i) ==> f i z IN Y) /\
        eventually (\i. beal_cone_env_typed (A i) si (f i)) beal_lm_u /\
        (!i y. y IN Y ==> x i y IN ring_carrier (beal_lm_r Lm i)) /\
        eventually
         (\i. !y z. y IN Y /\ z IN Y /\ ~(y = z)
                    ==> beal_cone_pm_av (beal_lm_pm Lm)
                          (ring_sub (beal_cone_pm_ring (beal_lm_pm Lm))
                             (beal_lm_lift Lm i (x i y))
                             (beal_lm_lift Lm i (x i z))) = &1)
         beal_lm_u /\
        &0 <= s
        ==> beal_pc_read_ub (beal_lm_series Lm) A
              (beal_pc_read_tap (beal_lm_series Lm) A c f)
              (beal_pc_probe_read (beal_lm_series Lm) si
                 (\i. ring_additive_group (beal_lm_r Lm i)) A
                 (beal_lm_ask Lm si a c s)
                 (\i z. x i (f i z)))
              (\i. (&(CARD Y) - &1) * s)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_LM_BOSE_IMPL_SETTING) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[FORALL_AND_THM] o
    GEN_REWRITE_RULE I [beal_pc_envs]) THEN
  MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `Beal_shape_id`] BEAL_LM_QUERY_BODY) THEN
  ASM_REWRITE_TAC[BEAL_LM_ASK_GROUPS_EQ] THEN DISCH_TAC THEN
  (* the two readings are realized: the tap body, the body of the query *)
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `Beal_shape_id`; `a:real^2`;
    `c:real^2`; `s:real`; `A:(B)beal_lm_iota->beal_env`;
    `\(i:(B)beal_lm_iota) (z:idx).
        (x:(B)beal_lm_iota->idx->idx) i (f i z)`]
   BEAL_LM_BOSE_IMPL_REALIZES_QUERY_BODY) THEN
  ASM_SIMP_TAC[BEAL_LM_ASK_GROUPS_EQ; GSYM beal_lm_ask] THEN
  ANTS_TAC THENL
   [FIRST_X_ASSUM(fun th ->
      MATCH_MP_TAC(MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT] EVENTUALLY_MONO) th) THEN
      GEN_TAC THEN REWRITE_TAC[] THEN
      MATCH_ACCEPT_TAC BEAL_CONE_ENV_TYPED_POST);
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`beal_lm_series (Lm:beal_lm)`; `A:(B)beal_lm_iota->beal_env`;
    `c:real^2`; `f:(B)beal_lm_iota->idx->idx`] BEAL_PC_READ_REALIZES_TAP) THEN
  ASM_REWRITE_TAC[BEAL_LM_SERIES_CLAUSES] THEN
  DISCH_THEN(fun rt -> DISCH_THEN(fun rs ->
    MATCH_MP_TAC(MATCH_MP (ONCE_REWRITE_RULE[TAUT
      `a /\ b /\ c /\ d /\ e /\ f /\ g /\ h ==> k <=>
       f /\ g ==> a /\ b /\ c /\ d /\ e /\ h ==> k`]
      BEAL_PC_READ_REALIZES_UB) (CONJ rt rs)))) THEN
  ASM_SIMP_TAC[BEAL_LM_SERIES_CLAUSES; BEAL_PC_READ_TAP; BEAL_CONE_BODY_TAP;
               BEAL_PC_PROBE_READ; BEAL_LM_ASK; RING_ADDITIVE_GROUP;
               BEAL_CONE_BODY_COMAP] THEN
  (* eventually the lifts of the labels have differences of absolute value 1 *)
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT]
    EVENTUALLY_MONO)) THEN
  X_GEN_TAC `i:(B)beal_lm_iota` THEN REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[REWRITE_RULE[BEAL_LM_ASK_GROUPS_EQ] (ISPECL
                [`p:num`; `Lm:beal_lm`; `i:(B)beal_lm_iota`;
                 `beal_cone_env_carrier ((A:(B)beal_lm_iota->beal_env) i)`;
                 `Beal_shape_id`] BEAL_LM_BOSE_IMPL_COMAP_QUERY_BODY);
               BEAL_LM_BOSE_IMPL_WEIGHTED_ID; BEAL_LM_BOSE_IMPL_SELECT_ID] THEN
  MATCH_MP_TAC BEAL_LM_BOSE_IMPL_FRAME_LE_ADD THEN
  ASM_SIMP_TAC[BEAL_CONE_BODY_TAP; BEAL_CONE_LEG_AT_SITE;
               BEAL_CONE_LEG_POWER] THEN
  MP_TAC(ISPECL
   [`beal_lm_pm (Lm:beal_lm)`;
    `beal_cone_env_carrier ((A:(B)beal_lm_iota->beal_env) i)`;
    `Y:idx->bool`; `c:real^2`; `(f:(B)beal_lm_iota->idx->idx) i`;
    `s:real`; `beal_cone_pm_scl (beal_lm_pm (Lm:beal_lm)) s`;
    `\y:idx. beal_lm_lift (Lm:beal_lm) i
               ((x:(B)beal_lm_iota->idx->idx) i y)`]
   BEAL_BOSE_SLICE_RESCUE_LABEL) THEN
  ASM_SIMP_TAC[BEAL_BOSE_LAWS_SUPPORT_LIFT_INT]);;

(* ------------------------------------------------------------------------- *)
(* The query laws of a local model.                                          *)
(* ------------------------------------------------------------------------- *)

(* From the sixteen theorems of the conjuncts: ten of                        *)
(* Beal/beal_bose_shears.ml, Beal/beal_bose_floor.ml,                        *)
(* Beal/beal_bose_coordinate.ml and the six of this file                     *)
let BEAL_LM_BOSE_IMPL_QUERY_LAWS = prove
 (`!p (Lm:beal_lm). beal_lm_local_model p Lm ==> beal_lm_query_laws p Lm`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[beal_lm_query_laws] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  (DISCH_TAC ORELSE ALL_TAC) THEN
  FIRST (map (fun th -> MATCH_MP_TAC th THEN EXISTS_TAC `p:num` THEN
                        ASM_REWRITE_TAC[] THEN NO_TAC)
   [BEAL_LM_BOSE_IMPL_SHIFT_QUERY; BEAL_LM_BOSE_IMPL_RES_QUERY;
    BEAL_LM_BOSE_IMPL_TAP_LE_QUERY; BEAL_LM_BOSE_IMPL_QUERY_LE_TAPS;
    BEAL_LM_BOSE_IMPL_QUERY_FLOOR; BEAL_LM_BOSE_IMPL_QUERY_MONO;
    BEAL_LM_BOSE_IMPL_QUERY_INTERP; BEAL_LM_BOSE_IMPL_PULL_QUERY_SCALE;
    BEAL_LM_BOSE_IMPL_PULL_QUERY_UNARY_LE; BEAL_LM_BOSE_IMPL_PULL_QUERY_UNARY;
    BEAL_LM_BOSE_IMPL_HAS_QUERY_COORD; BEAL_LM_BOSE_IMPL_HAS_QUERY_BILIN;
    BEAL_LM_BOSE_IMPL_CAP_QUERY; BEAL_LM_BOSE_IMPL_REALIZES_READ_ASK;
    BEAL_LM_BOSE_IMPL_REALIZES_TAP_SUP_READ_ASK;
    BEAL_LM_BOSE_IMPL_UB_TAP_READ_ASK]));;

type_invention_error := false;;
