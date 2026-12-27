(* ========================================================================= *)
(* Support lemmas for Beal/beal_bose_laws.ml: the auxiliary lemmas of the    *)
(* proofs of the six query laws of that file. The file has no definition.    *)
(*                                                                           *)
(*   BEAL_BOSE_LAWS_SUPPORT_ENVS        the fresh letter of a query is a     *)
(*                                      family of environments               *)
(*   BEAL_BOSE_LAWS_SUPPORT_TEST        the test of a probe on the groups of *)
(*                                      a query, on the atom environments of *)
(*                                      the carriers beal_prof_shape_x       *)
(*   BEAL_BOSE_LAWS_SUPPORT_UNARY       the common part of the proofs of     *)
(*                                      BEAL_LM_BOSE_IMPL_PULL_QUERY_UNARY   *)
(*                                      and _PULL_QUERY_UNARY_LE             *)
(*   BEAL_BOSE_LAWS_SUPPORT_LIFT_INT    the chosen lifts are integral        *)
(*                                      elements of the lab field            *)
(*                                                                           *)
(* Inputs: the needs lines of Beal/beal_bose_laws.ml (the statements of      *)
(* Beal/beal_bose_coordinate.ml, Beal/beal_bose_floor.ml,                    *)
(* Beal/beal_bose_shears.ml, Beal/beal_bose_weighted_powers.ml and the laws  *)
(* of the probe calculus).                                                   *)
(* Arithmetic priority: real; natural number variables are annotated.        *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_bose_coordinate.ml";;
needs "Beal/beal_bose.ml";;
needs "Beal/beal_bose_newton.ml";;
needs "Beal/beal_cone.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* Auxiliary facts: the fresh letter of a query is a family of               *)
(* environments; the shift of a query to the floor 0                         *)
(* (BEAL_LM_BOSE_IMPL_SHIFT_QUERY at the shift --a); the test of a probe on  *)
(* the groups of a query, on the atom environments of the carriers           *)
(* beal_prof_shape_x.                                                        *)
let BEAL_BOSE_LAWS_SUPPORT_ENVS = prove
 (`!p (Lm:beal_lm) si S.
        beal_lm_local_model p Lm
        ==> beal_pc_envs (\i. beal_cone_env_atom si
                                (beal_prof_shape_x S (beal_lm_r Lm i)))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[BEAL_PC_ENVS_ATOM; BEAL_PROF_SHAPE_X_NONEMPTY] THEN
  GEN_TAC THEN MATCH_MP_TAC BEAL_PROF_SHAPE_X_FINITE THEN
  ASM_MESON_TAC[BEAL_LM_FINITE]);;

let BEAL_BOSE_LAWS_SUPPORT_TEST = prove
 (`!(Lm:beal_lm) si S P.
        beal_lm_bose_impl_test (beal_lm_series Lm) si
          (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) P =
        beal_pc_probe_read (beal_lm_series Lm) si
          (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
          (\i. beal_cone_env_atom si (beal_prof_shape_x S (beal_lm_r Lm i)))
          P (\i x. x)`,
  REWRITE_TAC[beal_lm_bose_impl_test; BEAL_PROF_SHAPE_XGROUP]);;

(* The common part of BEAL_LM_BOSE_IMPL_PULL_QUERY_UNARY_LE and              *)
(* _PULL_QUERY_UNARY: the reduction of the two inequalities between the      *)
(* pullback and the query to inequalities between their tests at the floor 0 *)
(* (BEAL_BOSE_FLOOR_LE_OF_SHIFT, BEAL_PC_PROBE_SHIFT_PULL,                   *)
(* BEAL_BOSE_FLOOR_SHIFT_QUERY_NEG of Beal/beal_bose_floor.ml,               *)
(* BEAL_LM_BOSE_IMPL_LE_OF_TEST), and the realization of the test of the     *)
(* query by the weighted leg of the chosen lifts                             *)
(* (BEAL_LM_BOSE_IMPL_REALIZES_SELECT with BEAL_LM_BOSE_IMPL_SCORE_POW).     *)
let BEAL_BOSE_LAWS_SUPPORT_UNARY = prove
 (`!p (Lm:beal_lm) si S S' a c s (m:num) (n:num) g.
        beal_lm_local_model p Lm /\ beal_prof_shape_unary m n S S' g /\ &0 <= s
        ==> (beal_pc_read_le
               (beal_lm_bose_impl_test (beal_lm_series Lm) si
                  (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                  (beal_pc_probe_pull (beal_lm_series Lm) si
                     (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                     (\i. beal_prof_shape_xgroup S' (beal_lm_r Lm i))
                     (beal_lm_query Lm si S' (vec 0) (c + --a) (&n * s)) (vec 0)
                     (\i. beal_prof_shape_unary_xf S S' g (beal_lm_r Lm i))))
               (beal_lm_bose_impl_test (beal_lm_series Lm) si
                  (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                  (beal_lm_query Lm si S (vec 0) (c + --a) (&m * s)))
             ==> beal_pc_probe_le
                   (beal_pc_probe_pull (beal_lm_series Lm) si
                      (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                      (\i. beal_prof_shape_xgroup S' (beal_lm_r Lm i))
                      (beal_lm_query Lm si S' a c (&n * s)) a
                      (\i. beal_prof_shape_unary_xf S S' g (beal_lm_r Lm i)))
                   (beal_lm_query Lm si S a c (&m * s))) /\
            (beal_pc_read_le
               (beal_lm_bose_impl_test (beal_lm_series Lm) si
                  (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                  (beal_lm_query Lm si S (vec 0) (c + --a) (&m * s)))
               (beal_lm_bose_impl_test (beal_lm_series Lm) si
                  (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                  (beal_pc_probe_pull (beal_lm_series Lm) si
                     (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                     (\i. beal_prof_shape_xgroup S' (beal_lm_r Lm i))
                     (beal_lm_query Lm si S' (vec 0) (c + --a) (&n * s)) (vec 0)
                     (\i. beal_prof_shape_unary_xf S S' g (beal_lm_r Lm i))))
             ==> beal_pc_probe_le
                   (beal_lm_query Lm si S a c (&m * s))
                   (beal_pc_probe_pull (beal_lm_series Lm) si
                      (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                      (\i. beal_prof_shape_xgroup S' (beal_lm_r Lm i))
                      (beal_lm_query Lm si S' a c (&n * s)) a
                      (\i. beal_prof_shape_unary_xf S S' g (beal_lm_r Lm i)))) /\
            beal_pc_read (beal_lm_series Lm)
              (\i. beal_cone_env_atom si
                     (group_carrier (beal_prof_shape_xgroup S (beal_lm_r Lm i))))
              (beal_lm_bose_impl_test (beal_lm_series Lm) si
                 (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                 (beal_pc_probe_pull (beal_lm_series Lm) si
                    (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                    (\i. beal_prof_shape_xgroup S' (beal_lm_r Lm i))
                    (beal_lm_query Lm si S' (vec 0) (c + --a) (&n * s)) (vec 0)
                    (\i. beal_prof_shape_unary_xf S S' g (beal_lm_r Lm i)))) /\
            beal_pc_read (beal_lm_series Lm)
              (\i. beal_cone_env_atom si
                     (group_carrier (beal_prof_shape_xgroup S (beal_lm_r Lm i))))
              (beal_lm_bose_impl_test (beal_lm_series Lm) si
                 (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                 (beal_lm_query Lm si S (vec 0) (c + --a) (&m * s))) /\
            beal_pc_read_realizes (beal_lm_series Lm)
              (\i. beal_cone_env_atom si
                     (group_carrier (beal_prof_shape_xgroup S (beal_lm_r Lm i))))
              (beal_lm_bose_impl_test (beal_lm_series Lm) si
                 (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                 (beal_lm_query Lm si S (vec 0) (c + --a) (&m * s)))
              (\i. beal_cone_leg_at_site (beal_lm_pm Lm)
                     (beal_prof_shape_x S (beal_lm_r Lm i))
                     (beal_lm_bose_impl_weighted Lm
                        (beal_prof_shape_x S (beal_lm_r Lm i)) S
                        (ring_pow (beal_cone_pm_ring (beal_lm_pm Lm))
                           (beal_cone_pm_scl (beal_lm_pm Lm) s) m)
                        (beal_lm_bose_impl_select Lm i S))
                     (c + --a)) /\
            (!E u x. FINITE E
                       ==> beal_cone_body (beal_lm_pm Lm) E
                             (beal_cone_leg_at_site (beal_lm_pm Lm) E
                                (beal_lm_bose_impl_weighted Lm E S u x)
                                (c + --a)) /\
                           beal_cone_body (beal_lm_pm Lm) E
                             (beal_cone_leg_at_site (beal_lm_pm Lm) E
                                (beal_lm_bose_impl_weighted Lm E S' u x)
                                (c + --a))) /\
            (!i. FINITE (beal_prof_shape_x S (beal_lm_r Lm i)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_LM_BOSE_IMPL_SETTING) THEN
  FIRST_ASSUM(ASSUME_TAC o SPECL [`si:beal_sector`; `S:beal_shape`] o
    MATCH_MP BEAL_BOSE_LAWS_SUPPORT_ENVS) THEN
  SUBGOAL_THEN `&0 <= &n * s /\ &0 <= &m * s` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_MUL; REAL_POS]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o GEN `i:(B)beal_lm_iota` o CONJUNCT1 o
    SPEC `beal_lm_r (Lm:beal_lm) i` o MATCH_MP BEAL_PROF_SHAPE_UNARY_XF) THEN
  ASM_SIMP_TAC[BEAL_LM_BOSE_IMPL_TEST; BEAL_PC_PROBE_PULL] THEN
  MATCH_MP_TAC(TAUT `(a /\ b) /\ c ==> a /\ b /\ c`) THEN CONJ_TAC THENL
   [(* shift the floor to the origin; then the tests *)
    CONJ_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC BEAL_BOSE_FLOOR_LE_OF_SHIFT THEN
    MAP_EVERY EXISTS_TAC
     [`beal_lm_series (Lm:beal_lm)`; `si:beal_sector`;
      `\i:(B)beal_lm_iota. beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) i)`;
      `--a:real^2`] THEN
    ASM_SIMP_TAC[BEAL_PC_PROBE_PULL; BEAL_PC_PROBE_SHIFT_PULL;
                 BEAL_BOSE_FLOOR_SHIFT_QUERY_NEG; VECTOR_ADD_RINV] THEN
    MATCH_MP_TAC BEAL_LM_BOSE_IMPL_LE_OF_TEST THEN
    MAP_EVERY EXISTS_TAC
     [`beal_lm_series (Lm:beal_lm)`; `si:beal_sector`;
      `\i:(B)beal_lm_iota. beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) i)`] THEN
    ASM_SIMP_TAC[BEAL_PC_PROBE_PULL; BEAL_LM_BOSE_IMPL_TAP_LE_QUERY;
                 BEAL_PC_PROBE_TAP_LE_PULL];
    ALL_TAC] THEN
  REWRITE_TAC[BEAL_BOSE_LAWS_SUPPORT_TEST; BEAL_PROF_SHAPE_XGROUP] THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `S:beal_shape`;
    `c + --a:real^2`; `&m * s:real`;
    `ring_pow (beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm)))
       (beal_cone_pm_scl (beal_lm_pm Lm) s) m`;
    `\i:(B)beal_lm_iota.
        beal_cone_env_atom si (beal_prof_shape_x S (beal_lm_r (Lm:beal_lm) i))`;
    `\(i:(B)beal_lm_iota) (x:idx). x`]
   BEAL_LM_BOSE_IMPL_REALIZES_SELECT) THEN
  ASM_SIMP_TAC[RING_POW; BEAL_CONE_ENV_ATOM; BEAL_LM_BOSE_IMPL_ETYPE;
               ETA_AX] THEN
  DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC BEAL_LM_BOSE_IMPL_SCORE_POW THEN
  EXISTS_TAC `p:num` THEN ASM_SIMP_TAC[]);;

let BEAL_BOSE_LAWS_SUPPORT_LIFT_INT = prove
 (`!p (Lm:beal_lm) i x.
        beal_lm_local_model p Lm /\ x IN ring_carrier (beal_lm_r Lm i)
        ==> beal_lm_lift Lm i x IN beal_cone_pm_int (beal_lm_pm Lm)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[BEAL_CONE_PM_MEM_INT] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `i:(B)beal_lm_iota`; `x:idx`]
      BEAL_LM_LIFT_MEM) THEN
    MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `i:(B)beal_lm_iota`]
      BEAL_LM_S_SUBRING) THEN
    ASM_REWRITE_TAC[subring_of; SUBSET] THEN MESON_TAC[];
    MATCH_MP_TAC BEAL_LM_LIFT_AV THEN EXISTS_TAC `p:num` THEN
    ASM_REWRITE_TAC[]]);;

type_invention_error := false;;
