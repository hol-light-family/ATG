(* ========================================================================= *)
(* Testing a probe at a fresh letter (the reading of a probe along the       *)
(* identity, on the atom environment of its own groups) and, with it, the    *)
(* order laws of the query probes: the tap at the floor, the two taps,       *)
(* change of floor, monotonicity in the site and the score, shifts.          *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The first section is about any series: L:beal_series with               *)
(*   beal_pc_series L (type variables A, I), X, Y:I->(idx)group families of  *)
(*   finite abelian groups (beal_pc_groups, or through beal_pc_probe),       *)
(*   probes P, Q with beal_pc_probe L si X P, readings with beal_pc_read.    *)
(*   The test of P is the constant beal_lm_bose_impl_test L si X P: the      *)
(*   reading of P along the identity, a reading on the atom environments of  *)
(*   the carriers (BEAL_LM_BOSE_IMPL_TEST).                                  *)
(* - Equations between probes and between readings are HOL equalities; the   *)
(*   order is beal_pc_probe_le, beal_pc_read_le; the sup is                  *)
(*   beal_pc_probe_sup, beal_pc_read_sup; the equation of cost and length    *)
(*   (BEAL_LM_BOSE_IMPL_COST_TEST) is beal_asym_eq (FST L).                  *)
(* - BEAL_LM_BOSE_IMPL_READ_PULL, _TEST_PULL: P is a probe on X and f a      *)
(*   family of homomorphisms, group_homomorphism (Y i,X i) (f i) at every i; *)
(*   the pull of P along f is beal_pc_probe_pull L si Y X P (vec 0) f (the   *)
(*   constant takes the family Y of the domains first).                      *)
(* - The second section is about the queries of a local model, with the      *)
(*   series beal_lm_series Lm and the encoding of Beal/beal_bose.ml; the     *)
(*   environment of the test of a query is                                   *)
(*   \i. beal_cone_env_atom si (group_carrier (beal_prof_shape_xgroup S      *)
(*   (beal_lm_r Lm i))), whose carriers are beal_prof_shape_x S (beal_lm_r   *)
(*   Lm i) (BEAL_PROF_SHAPE_XGROUP).                                         *)
(* - BEAL_LM_BOSE_IMPL_TAP_LE_QUERY, _QUERY_LE_TAPS, _QUERY_FLOOR,           *)
(*   _QUERY_MONO have exactly the text of the conjuncts of                   *)
(*   beal_lm_query_laws (Beal/beal_bose.ml) under the hypothesis             *)
(*   beal_lm_local_model p Lm.                                               *)
(* - BEAL_LM_BOSE_IMPL_ETYPE holds for every net and every family of sets.   *)
(* - BEAL_LM_BOSE_IMPL_HAS_SHIFT_QUERY needs no hypothesis on the world or   *)
(*   the value (both sides are normalized probes; beal_pc_world_shift W      *)
(*   (--a) is a world iff W is: BEAL_PC_WORLD_SHIFT).                        *)
(* Inputs: Beal/beal_bose_shears.ml (with it the reading laws and the        *)
(* identities of the probe calculus and the cost laws of Beal/beal_cone.ml). *)
(* Lemmas of the proofs: BEAL_BOSE_FLOOR_ENVS_ATOM, _SEES_TEST, _TAP_ZERO    *)
(* (the test of a probe and the tap at the origin in terms of the            *)
(* assignment of the atom environment; any series), _LE_OF_SHIFT (an         *)
(* inequality of probes from that of their shifts; any series), _LM (the     *)
(* typing facts of the queries of a local model), _SHIFT_QUERY_NEG, and the  *)
(* statements at the floor 0 from which the general ones follow after        *)
(* shifting by --a: _QUERY_LE_TAPS_ZERO, _QUERY_FLOOR_ZERO,                  *)
(* _QUERY_SCORE_ZERO.                                                        *)
(* Proofs: from the laws of the probe calculus, the statements of            *)
(* Beal/beal_bose_shears.ml and Beal/beal_bose_weighted_powers.ml and the    *)
(* definitions of the order and the sup of probes and readings.              *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 30 of the 32 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_bose_shears.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Testing at a fresh letter (any series).                                   *)
(* ------------------------------------------------------------------------- *)

let BEAL_LM_BOSE_IMPL_ETYPE = prove
 (`!(u:(I)net) si (X:I->idx->bool) (f:I->idx->V).
        eventually
         (\i. beal_cone_env_typed (beal_cone_env_atom si (X i)) si (f i)) u`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC ALWAYS_EVENTUALLY THEN
  REWRITE_TAC[BEAL_CONE_ENV_TYPED_ATOM]);;

(* The test: read a probe on a fresh letter *)
let beal_lm_bose_impl_test = new_definition
 `beal_lm_bose_impl_test (L:beal_series) (si:beal_sector) (X:I->(idx)group)
                         (P:beal_probe) =
    beal_pc_probe_read L si X
      (\i. beal_cone_env_atom si (group_carrier (X i))) P (\i x:idx. x)`;;

(* typing of the test (from BEAL_PC_PROBE_READ) *)
let BEAL_LM_BOSE_IMPL_TEST = prove
 (`!(L:beal_series) si X P.
        beal_pc_series L /\ beal_pc_probe L si X P
        ==> beal_pc_read L (\i. beal_cone_env_atom si (group_carrier (X i)))
              (beal_lm_bose_impl_test L si X P)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_lm_bose_impl_test] THEN
  MATCH_MP_TAC BEAL_PC_PROBE_READ THEN
  ASM_REWRITE_TAC[BEAL_CONE_ENV_ATOM; beal_pc_envs] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_PC_PROBE_GROUPS) THEN
  SIMP_TAC[beal_pc_groups; GROUP_CARRIER_NONEMPTY]);;

let BEAL_LM_BOSE_IMPL_COST_TEST = prove
 (`!(L:beal_series) si X P.
        beal_pc_series L /\ beal_pc_probe L si X P /\
        beal_pc_probe_le (beal_pc_probe_tap L si X (vec 0)) P
        ==> beal_asym_eq (FST L)
              (beal_pc_read_cost L (\i. beal_cone_env_atom si (group_carrier (X i)))
                 (beal_lm_bose_impl_test L si X P))
              (beal_pc_probe_len L si X P)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_lm_bose_impl_test] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PC_PROBE_GROUPS) THEN
  MP_TAC(ISPECL [`L:beal_series`; `si:beal_sector`; `X:I->(idx)group`;
                 `P:beal_probe`] BEAL_PC_PROBE_COST_READ_ID) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_PC_PROBE_DEFECT_TAP_RIGHT) THEN
  MP_TAC(ISPECL [`L:beal_series`; `si:beal_sector`; `X:I->(idx)group`;
                 `P:beal_probe`] BEAL_PC_PROBE_CAP_ZERO) THEN
  ASM_REWRITE_TAC[] THEN SMT_TAC[BEAL_ASYM_EQ_TRANS]);;

(* the atom environments of a family of finite groups are environments with  *)
(* finite nonempty carriers                                                  *)
let BEAL_BOSE_FLOOR_ENVS_ATOM = prove
 (`!si (X:I->(idx)group).
        beal_pc_groups X
        ==> beal_pc_envs (\i. beal_cone_env_atom si (group_carrier (X i)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_pc_groups; beal_pc_envs] THEN
  SIMP_TAC[BEAL_CONE_ENV_ATOM; GROUP_CARRIER_NONEMPTY]);;

(* what a world sees in the test of a probe (BEAL_PC_WORLD_SEES_READ with    *)
(* BEAL_LM_BOSE_IMPL_ETYPE at the identity), for every value                 *)
let BEAL_BOSE_FLOOR_SEES_TEST = prove
 (`!(L:beal_series) si X P W x.
        beal_pc_series L /\ beal_pc_probe L si X P
        ==> (beal_lm_bose_impl_test L si X P W x <=>
             beal_pc_world_assigns L W
               (\i. beal_cone_env_atom si (group_carrier (X i))) x /\
             P W x)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PC_PROBE_GROUPS) THEN
  MATCH_MP_TAC(TAUT
   `!c. (a ==> c) /\ (b ==> c) /\ (c ==> (a <=> d /\ b))
        ==> (a <=> d /\ b)`) THEN
  EXISTS_TAC
   `beal_pc_val (\i. group_carrier ((X:I->(idx)group) i)) (x:beal_val)` THEN
  REPEAT CONJ_TAC THEN DISCH_TAC THENL
   [MP_TAC(ISPECL
     [`L:beal_series`;
      `\i. beal_cone_env_atom si (group_carrier ((X:I->(idx)group) i))`;
      `beal_lm_bose_impl_test (L:beal_series) si X P`;
      `W:(A,I)beal_pc_world`; `x:beal_val`] BEAL_PC_READ_NORMAL) THEN
    ASM_SIMP_TAC[BEAL_LM_BOSE_IMPL_TEST; BEAL_CONE_ENV_ATOM];
    ASM_MESON_TAC[BEAL_PC_PROBE_NORMAL];
    ASM_SIMP_TAC[beal_lm_bose_impl_test; BEAL_BOSE_FLOOR_ENVS_ATOM;
                 REWRITE_RULE[beal_pc_world_sees; beal_pc_world_has]
                   BEAL_PC_WORLD_SEES_READ;
                 BEAL_CONE_ENV_ATOM; BEAL_LM_BOSE_IMPL_ETYPE; ETA_AX]]);;

(* the tap at the origin holds exactly of the typed values that the world    *)
(* assigns on the atom environment (BEAL_PC_WORLD_HAS_TAP with               *)
(* BEAL_PC_WORLD_ASSIGNS_ATOM)                                               *)
let BEAL_BOSE_FLOOR_TAP_ZERO = prove
 (`!(L:beal_series) si X W x.
        beal_pc_series L /\ beal_pc_groups X
        ==> (beal_pc_probe_tap L si X (vec 0) W x <=>
             beal_pc_world L W /\
             beal_pc_val (\i. group_carrier (X i)) x /\
             beal_pc_world_assigns L W
               (\i. beal_cone_env_atom si (group_carrier (X i))) x)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(TAUT
   `(a ==> w /\ v) /\ (w /\ v ==> (a <=> d)) ==> (a <=> w /\ v /\ d)`) THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[BEAL_PC_PROBE_NORMAL; BEAL_PC_PROBE_TAP];
    STRIP_TAC THEN
    ASM_SIMP_TAC[REWRITE_RULE[beal_pc_world_has] BEAL_PC_WORLD_HAS_TAP;
                 BEAL_PC_WORLD_ASSIGNS_ATOM]]);;

let BEAL_LM_BOSE_IMPL_LE_OF_TEST = prove
 (`!(L:beal_series) si X P Q.
        beal_pc_series L /\ beal_pc_probe L si X P /\
        beal_pc_probe L si X Q /\
        beal_pc_probe_le (beal_pc_probe_tap L si X (vec 0)) Q /\
        beal_pc_read_le (beal_lm_bose_impl_test L si X P)
                        (beal_lm_bose_impl_test L si X Q)
        ==> beal_pc_probe_le P Q`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_pc_probe_le; beal_pc_read_le] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PC_PROBE_GROUPS) THEN
  MAP_EVERY X_GEN_TAC [`W:(A,I)beal_pc_world`; `x:beal_val`] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`W:(A,I)beal_pc_world`; `x:beal_val`]) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`W:(A,I)beal_pc_world`; `x:beal_val`]) THEN
  ASM_SIMP_TAC[BEAL_BOSE_FLOOR_SEES_TEST; BEAL_BOSE_FLOOR_TAP_ZERO]);;

let BEAL_LM_BOSE_IMPL_EQ_OF_TEST = prove
 (`!(L:beal_series) si X P Q.
        beal_pc_series L /\ beal_pc_probe L si X P /\
        beal_pc_probe L si X Q /\
        beal_pc_probe_le (beal_pc_probe_tap L si X (vec 0)) P /\
        beal_pc_probe_le (beal_pc_probe_tap L si X (vec 0)) Q /\
        beal_lm_bose_impl_test L si X P = beal_lm_bose_impl_test L si X Q
        ==> P = Q`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_PC_PROBE_LE_ANTISYM THEN
  CONJ_TAC THEN MATCH_MP_TAC BEAL_LM_BOSE_IMPL_LE_OF_TEST THEN
  MAP_EVERY EXISTS_TAC
   [`L:beal_series`; `si:beal_sector`; `X:I->(idx)group`] THEN
  ASM_REWRITE_TAC[beal_pc_read_le]);;

let BEAL_LM_BOSE_IMPL_TEST_SUP = prove
 (`!(L:beal_series) si X P Q.
        beal_pc_series L /\ beal_pc_probe L si X P /\
        beal_pc_probe L si X Q
        ==> beal_lm_bose_impl_test L si X (beal_pc_probe_sup P Q) =
            beal_pc_read_sup (beal_lm_bose_impl_test L si X P)
                             (beal_lm_bose_impl_test L si X Q)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_lm_bose_impl_test] THEN
  MATCH_MP_TAC BEAL_PC_PROBE_READ_SUP THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PC_PROBE_GROUPS) THEN
  ASM_SIMP_TAC[BEAL_BOSE_FLOOR_ENVS_ATOM; BEAL_CONE_ENV_ATOM;
               BEAL_LM_BOSE_IMPL_ETYPE]);;

let BEAL_LM_BOSE_IMPL_TEST_TAP = prove
 (`!(L:beal_series) si X a.
        beal_pc_series L /\ beal_pc_groups X
        ==> beal_lm_bose_impl_test L si X (beal_pc_probe_tap L si X a) =
            beal_pc_read_tap L (\i. beal_cone_env_atom si (group_carrier (X i)))
              a (\i x:idx. x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_lm_bose_impl_test] THEN
  MATCH_MP_TAC BEAL_PC_PROBE_READ_TAP THEN
  ASM_SIMP_TAC[BEAL_BOSE_FLOOR_ENVS_ATOM; BEAL_CONE_ENV_ATOM;
               BEAL_LM_BOSE_IMPL_ETYPE]);;

(* an inequality of probes follows from the inequality of their shifts *)
let BEAL_BOSE_FLOOR_LE_OF_SHIFT = prove
 (`!(L:beal_series) si X P Q a.
        beal_pc_series L /\ beal_pc_probe L si X P /\
        beal_pc_probe L si X Q /\
        beal_pc_probe_le (beal_pc_probe_shift L si X P a)
                         (beal_pc_probe_shift L si X Q a)
        ==> beal_pc_probe_le P Q`,
  MESON_TAC[BEAL_PC_PROBE_SHIFT_LE_SHIFT_IFF]);;

let BEAL_LM_BOSE_IMPL_EQ_OF_SHIFT = prove
 (`!(L:beal_series) si X P Q a.
        beal_pc_series L /\ beal_pc_probe L si X P /\
        beal_pc_probe L si X Q /\
        beal_pc_probe_shift L si X P a = beal_pc_probe_shift L si X Q a
        ==> P = Q`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_PC_PROBE_LE_ANTISYM THEN
  CONJ_TAC THEN MATCH_MP_TAC BEAL_BOSE_FLOOR_LE_OF_SHIFT THEN
  MAP_EVERY EXISTS_TAC
   [`L:beal_series`; `si:beal_sector`; `X:I->(idx)group`; `a:real^2`] THEN
  ASM_REWRITE_TAC[beal_pc_probe_le]);;

(* P on X, f i a homomorphism from Y i to X i, g into Y *)
let BEAL_LM_BOSE_IMPL_READ_PULL = prove
 (`!(L:beal_series) si X Y A P f g.
        beal_pc_series L /\ beal_pc_probe L si X P /\ beal_pc_groups Y /\
        (!i. group_homomorphism (Y i,X i) (f i)) /\ beal_pc_envs A /\
        (!i z. z IN (beal_cone_env_carrier (A i)) ==> g i z IN group_carrier (Y i)) /\
        eventually (\i. beal_cone_env_typed (A i) si (g i)) (FST L)
        ==> beal_pc_probe_read L si Y A
              (beal_pc_probe_pull L si Y X P (vec 0) f) g =
            beal_pc_probe_read L si X A P (\i z. f i (g i z))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_PCI_HOM_FACTS) THEN
  SUBGOAL_THEN
   `eventually (\i. beal_cone_env_typed ((A:I->beal_env) i) si
                      (\z. (f:I->idx->idx) i ((g:I->idx->idx) i z)))
               (FST (L:beal_series))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT]
      EVENTUALLY_MONO)) THEN
    GEN_TAC THEN REWRITE_TAC[] THEN MATCH_ACCEPT_TAC BEAL_CONE_ENV_TYPED_POST;
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PC_READ_EXT THEN
  MAP_EVERY EXISTS_TAC [`L:beal_series`; `A:I->beal_env`] THEN
  ASM_SIMP_TAC[BEAL_PC_PROBE_READ; BEAL_PC_PROBE_PULL] THEN
  REWRITE_TAC[beal_pc_val] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_PC_WORLD_SEES_READ; BEAL_PC_PROBE_PULL;
               BEAL_PC_WORLD_HAS_PULL; BEAL_PC_WORLD_HAS_TAP; beal_pc_val;
               BEAL_PC_WORLD_ASSIGNS_TYPED; BEAL_PC_WORLD_AT_MAP;
               BEAL_PC_WORLD_ASSIGNS_ZERO]);;

let BEAL_LM_BOSE_IMPL_TEST_PULL = prove
 (`!(L:beal_series) si X Y P f.
        beal_pc_series L /\ beal_pc_probe L si X P /\ beal_pc_groups Y /\
        (!i. group_homomorphism (Y i,X i) (f i))
        ==> beal_lm_bose_impl_test L si Y
              (beal_pc_probe_pull L si Y X P (vec 0) f) =
            beal_pc_probe_read L si X (\i. beal_cone_env_atom si (group_carrier (Y i)))
              P f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_lm_bose_impl_test] THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `si:beal_sector`; `X:I->(idx)group`; `Y:I->(idx)group`;
    `\i. beal_cone_env_atom si (group_carrier ((Y:I->(idx)group) i))`;
    `P:beal_probe`; `f:I->idx->idx`; `\(i:I) (x:idx). x`]
   BEAL_LM_BOSE_IMPL_READ_PULL) THEN
  ASM_SIMP_TAC[BEAL_BOSE_FLOOR_ENVS_ATOM; BEAL_CONE_ENV_ATOM;
               BEAL_LM_BOSE_IMPL_ETYPE; ETA_AX]);;

(* ------------------------------------------------------------------------- *)
(* Query and tap (local models).                                             *)
(* ------------------------------------------------------------------------- *)

(* the typing facts of the queries of a local model, collected               *)
let BEAL_BOSE_FLOOR_LM = prove
 (`!p (Lm:beal_lm).
        beal_lm_local_model p Lm
        ==> beal_pc_series (beal_lm_series Lm) /\
            beal_cone_price_model (beal_lm_pm Lm) /\
            (!S. beal_pc_groups (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))) /\
            (!S i. FINITE (beal_prof_shape_x S (beal_lm_r Lm i))) /\
            (!si S a c s.
                beal_pc_probe (beal_lm_series Lm) si
                  (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                  (beal_lm_query Lm si S a c s)) /\
            (!S a c s i.
                beal_cone_body (beal_lm_pm Lm)
                  (beal_prof_shape_x S (beal_lm_r Lm i))
                  (beal_lm_query_body Lm S a c s i)) /\
            (!S s i.
                beal_cone_leg (beal_lm_pm Lm)
                  (beal_prof_shape_x S (beal_lm_r Lm i))
                  (beal_lm_query_leg Lm S s i)) /\
            (!si S.
                beal_pc_envs
                  (\i. beal_cone_env_atom si
                         (group_carrier
                            (beal_prof_shape_xgroup S (beal_lm_r Lm i)))))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_SERIES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_PM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_QUERY_GROUPS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_QUERY) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_QUERY_BODY) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_QUERY_LEG) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_FINITE) THEN
  ASM_SIMP_TAC[BEAL_PROF_SHAPE_X_FINITE] THEN REPEAT GEN_TAC THEN
  MATCH_MP_TAC BEAL_BOSE_FLOOR_ENVS_ATOM THEN ASM_REWRITE_TAC[]);;

let BEAL_LM_BOSE_IMPL_REALIZES_TEST = prove
 (`!p (Lm:beal_lm) si S a c s.
        beal_lm_local_model p Lm /\ &0 <= s
        ==> beal_pc_read_realizes (beal_lm_series Lm)
              (\i. beal_cone_env_atom si (group_carrier (beal_prof_shape_xgroup S (beal_lm_r Lm i))))
              (beal_lm_bose_impl_test (beal_lm_series Lm) si
                 (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                 (beal_lm_query Lm si S a c s))
              (beal_lm_query_body Lm S a c s)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_BOSE_FLOOR_LM) THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `S:beal_shape`; `a:real^2`;
    `c:real^2`; `s:real`;
    `\i:(B)beal_lm_iota. beal_cone_env_atom si
        (group_carrier (beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) i)))`;
    `\(i:(B)beal_lm_iota) (x:idx). x`]
   BEAL_LM_BOSE_IMPL_REALIZES_QUERY_BODY) THEN
  ASM_REWRITE_TAC[BEAL_LM_BOSE_IMPL_ETYPE; beal_lm_bose_impl_test] THEN
  ASM_SIMP_TAC[BEAL_CONE_ENV_ATOM; BEAL_PROF_SHAPE_XGROUP;
               BEAL_CONE_BODY_COMAP_ID; ETA_AX]);;

let BEAL_LM_BOSE_IMPL_REALIZES_TEST_LEG = prove
 (`!p (Lm:beal_lm) si S c s.
        beal_lm_local_model p Lm /\ &0 <= s
        ==> beal_pc_read_realizes (beal_lm_series Lm)
              (\i. beal_cone_env_atom si (group_carrier (beal_prof_shape_xgroup S (beal_lm_r Lm i))))
              (beal_lm_bose_impl_test (beal_lm_series Lm) si
                 (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                 (beal_lm_query Lm si S (vec 0) c s))
              (\i. beal_cone_leg_at_site (beal_lm_pm Lm)
                     (beal_prof_shape_x S (beal_lm_r Lm i))
                     (beal_lm_query_leg Lm S s i) c)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_BOSE_FLOOR_LM) THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `S:beal_shape`; `vec 0:real^2`;
    `c:real^2`; `s:real`] BEAL_LM_BOSE_IMPL_REALIZES_TEST) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`beal_lm_series (Lm:beal_lm)`;
    `\i:(B)beal_lm_iota. beal_cone_env_atom si
        (group_carrier (beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) i)))`;
    `beal_lm_bose_impl_test (beal_lm_series (Lm:beal_lm)) si
       (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
       (beal_lm_query Lm si S (vec 0) c s)`;
    `\i:(B)beal_lm_iota. beal_cone_leg_at_site (beal_lm_pm (Lm:beal_lm))
                     (beal_prof_shape_x S (beal_lm_r Lm i))
                     (beal_lm_query_leg Lm S s i) c`;
    `\(i:(B)beal_lm_iota) (x:idx). x`]
   BEAL_PC_READ_REALIZES_ADD_TAP_ZERO_IFF) THEN
  ASM_SIMP_TAC[BEAL_LM_BOSE_IMPL_TEST; BEAL_LM_SERIES_CLAUSES;
               BEAL_CONE_ENV_ATOM; BEAL_PROF_SHAPE_XGROUP] THEN
  ANTS_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC BEAL_CONE_LEG_AT_SITE THEN
    ASM_SMT_TAC[BEAL_LM_QUERY_LEG];
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[GSYM beal_lm_query_body; ETA_AX]);;

let BEAL_LM_BOSE_IMPL_TAP_ZERO_LE = prove
 (`!p (Lm:beal_lm) si S c s.
        beal_lm_local_model p Lm /\ &0 <= s
        ==> beal_pc_probe_le
              (beal_pc_probe_tap (beal_lm_series Lm) si
                 (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) (vec 0))
              (beal_lm_query Lm si S (vec 0) c s)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_BOSE_FLOOR_LM) THEN
  REWRITE_TAC[GSYM BEAL_PC_PROBE_SUP_EQ_LEFT] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC BEAL_PC_PROBE_EQ_OF_LEN THEN
  MAP_EVERY EXISTS_TAC
   [`beal_lm_series (Lm:beal_lm)`; `si:beal_sector`;
    `\i:(B)beal_lm_iota. beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) i)`] THEN
  ASM_SIMP_TAC[BEAL_PC_PROBE_SUP; BEAL_PC_PROBE_TAP;
               BEAL_PC_PROBE_LE_SUP_LEFT] THEN
  MP_TAC(ISPECL
   [`beal_lm_series (Lm:beal_lm)`; `si:beal_sector`;
    `\i:(B)beal_lm_iota. beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) i)`;
    `beal_lm_query_body (Lm:beal_lm) S (vec 0) c s`]
   BEAL_PC_PROBE_LEN_OF_BODY) THEN
  MP_TAC(ISPECL
   [`beal_lm_series (Lm:beal_lm)`;
    `\i:(B)beal_lm_iota. beal_cone_env_atom si
        (group_carrier (beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) i)))`;
    `beal_lm_bose_impl_test (beal_lm_series (Lm:beal_lm)) si
       (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
       (beal_lm_query Lm si S (vec 0) c s)`;
    `\i:(B)beal_lm_iota. beal_cone_leg_at_site (beal_lm_pm (Lm:beal_lm))
                     (beal_prof_shape_x S (beal_lm_r Lm i))
                     (beal_lm_query_leg Lm S s i) c`]
   BEAL_PC_READ_REALIZES_COST) THEN
  MP_TAC(ISPECL
   [`beal_lm_series (Lm:beal_lm)`; `si:beal_sector`;
    `\i:(B)beal_lm_iota. beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) i)`;
    `beal_lm_query (Lm:beal_lm) si S (vec 0) c s`]
   BEAL_PC_PROBE_COST_READ_ID) THEN
  MP_TAC(ISPECL
   [`beal_lm_series (Lm:beal_lm)`; `si:beal_sector`;
    `\i:(B)beal_lm_iota. beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) i)`]
   BEAL_PC_PROBE_LEN_TAP_ZERO) THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `S:beal_shape`; `c:real^2`;
    `s:real`] BEAL_LM_BOSE_IMPL_REALIZES_TEST_LEG) THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `S:beal_shape`; `vec 0:real^2`; `c:real^2`;
    `s:real`] BEAL_LM_BOSE_IMPL_VALID_QUERY) THEN
  ASM_SIMP_TAC[BEAL_LM_BOSE_IMPL_TEST; BEAL_LM_SERIES_CLAUSES;
               BEAL_CONE_ENV_ATOM; BEAL_PROF_SHAPE_XGROUP;
               BEAL_CONE_LEG_AT_SITE] THEN
  DISCH_THEN(K ALL_TAC) THEN DISCH_THEN(K ALL_TAC) THEN
  REWRITE_TAC[beal_lm_bose_impl_test; beal_lm_query_body;
              BEAL_PROF_SHAPE_XGROUP; GSYM BEAL_LM_QUERY_DEF;
              beal_pc_probe_defect] THEN
  DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 -> DISCH_THEN(fun th3 ->
    DISCH_THEN(fun th4 -> BEAL_ASYM_ARITH_TAC[th1; th2; th3; th4])))));;

(* BEAL_LM_BOSE_IMPL_SHIFT_QUERY at --a: the floor moves to the origin *)
let BEAL_BOSE_FLOOR_SHIFT_QUERY_NEG = prove
 (`!p (Lm:beal_lm) si S a c s.
        beal_lm_local_model p Lm /\ &0 <= s
        ==> beal_pc_probe_shift (beal_lm_series Lm) si
              (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
              (beal_lm_query Lm si S a c s) (--a) =
            beal_lm_query Lm si S (vec 0) (c + --a) s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `S:beal_shape`; `a:real^2`;
    `c:real^2`; `s:real`; `--a:real^2`] BEAL_LM_BOSE_IMPL_SHIFT_QUERY) THEN
  ASM_REWRITE_TAC[VECTOR_ADD_RINV]);;

(* a conjunct of beal_lm_query_laws *)
let BEAL_LM_BOSE_IMPL_TAP_LE_QUERY = prove
 (`!p (Lm:beal_lm) si S a c s.
        beal_lm_local_model p Lm /\
        &0 <= s
        ==> beal_pc_probe_le
              (beal_pc_probe_tap (beal_lm_series Lm) si
                 (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) a)
              (beal_lm_query Lm si S a c s)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_BOSE_FLOOR_LM) THEN
  MATCH_MP_TAC BEAL_BOSE_FLOOR_LE_OF_SHIFT THEN
  MAP_EVERY EXISTS_TAC
   [`beal_lm_series (Lm:beal_lm)`; `si:beal_sector`;
    `\i:(B)beal_lm_iota. beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) i)`;
    `--a:real^2`] THEN
  ASM_SIMP_TAC[BEAL_PC_PROBE_TAP; BEAL_PC_PROBE_SHIFT_TAP;
               BEAL_BOSE_FLOOR_SHIFT_QUERY_NEG; VECTOR_ADD_RINV;
               BEAL_LM_BOSE_IMPL_TAP_ZERO_LE]);;

(* BEAL_LM_BOSE_IMPL_QUERY_LE_TAPS at the floor 0 *)
let BEAL_BOSE_FLOOR_QUERY_LE_TAPS_ZERO = prove
 (`!p (Lm:beal_lm) si S c s.
        beal_lm_local_model p Lm /\ &0 <= s
        ==> beal_pc_probe_le
              (beal_lm_query Lm si S (vec 0) c s)
              (beal_pc_probe_sup
                 (beal_pc_probe_tap (beal_lm_series Lm) si
                    (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) (vec 0))
                 (beal_pc_probe_tap (beal_lm_series Lm) si
                    (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) c))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_BOSE_FLOOR_LM) THEN
  MATCH_MP_TAC BEAL_LM_BOSE_IMPL_LE_OF_TEST THEN
  MAP_EVERY EXISTS_TAC
   [`beal_lm_series (Lm:beal_lm)`; `si:beal_sector`;
    `\i:(B)beal_lm_iota. beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) i)`] THEN
  ASM_SIMP_TAC[BEAL_PC_PROBE_SUP; BEAL_PC_PROBE_TAP; BEAL_PC_PROBE_LE_SUP_LEFT;
               BEAL_LM_BOSE_IMPL_TEST_SUP; BEAL_LM_BOSE_IMPL_TEST_TAP] THEN
  (* the three readings of the goal are realized: the query body, two taps *)
  W(fun (asl,w) ->
    MP_TAC(PART_MATCH (rand o rator o rand)
      (ISPEC `p:num` BEAL_LM_BOSE_IMPL_REALIZES_TEST) (lhand w)) THEN
    MAP_EVERY (MP_TAC o PART_MATCH (rand o rator o rand)
      BEAL_PC_READ_REALIZES_TAP) [rand(rand w); lhand(rand w)]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun r0 -> DISCH_THEN(fun rc ->
    MP_TAC(MATCH_MP BEAL_BOSE_SHEARS_SUP_OF_REALIZES (CONJ r0 rc)))) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_PC_READ_TAP; BEAL_LM_SERIES_CLAUSES; BEAL_CONE_ENV_ATOM;
                 BEAL_PROF_SHAPE_XGROUP; BEAL_CONE_BODY_TAP];
    ALL_TAC] THEN
  DISCH_THEN(fun rsup -> DISCH_THEN(fun rq ->
    MATCH_MP_TAC(MATCH_MP BEAL_BOSE_SHEARS_LE_OF_REALIZES (CONJ rq rsup)))) THEN
  ASM_SIMP_TAC[BEAL_LM_BOSE_IMPL_TEST; BEAL_PC_READ_SUP; BEAL_PC_READ_TAP;
               BEAL_LM_SERIES_CLAUSES; BEAL_CONE_ENV_ATOM;
               BEAL_PROF_SHAPE_XGROUP; BEAL_CONE_BODY_ADD;
               BEAL_CONE_BODY_TAP] THEN
  MATCH_MP_TAC ALWAYS_EVENTUALLY THEN REWRITE_TAC[] THEN GEN_TAC THEN
  MATCH_MP_TAC BEAL_LM_BOSE_IMPL_QUERY_BODY_LE_TAPS THEN
  EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[]);;

(* a conjunct of beal_lm_query_laws *)
let BEAL_LM_BOSE_IMPL_QUERY_LE_TAPS = prove
 (`!p (Lm:beal_lm) si S a c s.
        beal_lm_local_model p Lm /\
        &0 <= s
        ==> beal_pc_probe_le
              (beal_lm_query Lm si S a c s)
              (beal_pc_probe_sup
                 (beal_pc_probe_tap (beal_lm_series Lm) si
                    (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) a)
                 (beal_pc_probe_tap (beal_lm_series Lm) si
                    (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) c))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_BOSE_FLOOR_LM) THEN
  MATCH_MP_TAC BEAL_BOSE_FLOOR_LE_OF_SHIFT THEN
  MAP_EVERY EXISTS_TAC
   [`beal_lm_series (Lm:beal_lm)`; `si:beal_sector`;
    `\i:(B)beal_lm_iota. beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) i)`;
    `--a:real^2`] THEN
  ASM_SIMP_TAC[BEAL_PC_PROBE_SUP; BEAL_PC_PROBE_TAP; BEAL_PC_PROBE_SHIFT_SUP;
               BEAL_PC_PROBE_SHIFT_TAP; BEAL_BOSE_FLOOR_SHIFT_QUERY_NEG;
               VECTOR_ADD_RINV; BEAL_BOSE_FLOOR_QUERY_LE_TAPS_ZERO]);;

(* BEAL_LM_BOSE_IMPL_QUERY_FLOOR from the floor 0 *)
let BEAL_BOSE_FLOOR_QUERY_FLOOR_ZERO = prove
 (`!p (Lm:beal_lm) si S b c s.
        beal_lm_local_model p Lm /\ &0 <= s /\
        (!r. r IN beal_cone_sector_set si
             ==> beal_cone_temp r (vec 0) <= beal_cone_temp r b)
        ==> beal_pc_probe_sup
              (beal_lm_query Lm si S (vec 0) c s)
              (beal_pc_probe_tap (beal_lm_series Lm) si
                 (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) b) =
            beal_lm_query Lm si S b c s`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_BOSE_FLOOR_LM) THEN
  MATCH_MP_TAC BEAL_LM_BOSE_IMPL_EQ_OF_TEST THEN
  MAP_EVERY EXISTS_TAC
   [`beal_lm_series (Lm:beal_lm)`; `si:beal_sector`;
    `\i:(B)beal_lm_iota. beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) i)`] THEN
  ASM_SIMP_TAC[BEAL_PC_PROBE_SUP; BEAL_PC_PROBE_TAP] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_PC_PROBE_LE_TRANS THEN
    EXISTS_TAC `beal_lm_query (Lm:beal_lm) si S (vec 0) c s` THEN
    ASM_SIMP_TAC[BEAL_PC_PROBE_LE_SUP_LEFT; BEAL_LM_BOSE_IMPL_TAP_ZERO_LE];
    MATCH_MP_TAC BEAL_PC_PROBE_LE_TRANS THEN
    EXISTS_TAC
     `beal_pc_probe_tap (beal_lm_series (Lm:beal_lm)) si
        (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) b` THEN
    ASM_SIMP_TAC[BEAL_PC_PROBE_TAP_MONO; BEAL_LM_BOSE_IMPL_TAP_LE_QUERY];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_LM_BOSE_IMPL_TEST_SUP; BEAL_PC_PROBE_TAP;
               BEAL_LM_BOSE_IMPL_TEST_TAP] THEN
  ONCE_REWRITE_TAC[BEAL_PC_READ_SUP_SYM] THEN
  (* the readings of the goal are realized: a tap and a leg, the query body *)
  W(fun (asl,w) ->
    MP_TAC(PART_MATCH (rand o rator o rand)
      (ISPEC `p:num` BEAL_LM_BOSE_IMPL_REALIZES_TEST) (rand w)) THEN
    MP_TAC(PART_MATCH (rand o rator o rand)
      (ISPEC `p:num` BEAL_LM_BOSE_IMPL_REALIZES_TEST_LEG) (rand(lhand w))) THEN
    MP_TAC(PART_MATCH (rand o rator o rand)
      BEAL_PC_READ_REALIZES_TAP (lhand(lhand w)))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun rt -> DISCH_THEN(fun rl ->
    MP_TAC(MATCH_MP BEAL_BOSE_SHEARS_SUP_OF_REALIZES (CONJ rt rl)))) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_PC_READ_TAP; BEAL_LM_BOSE_IMPL_TEST;
                 BEAL_LM_SERIES_CLAUSES; BEAL_CONE_ENV_ATOM;
                 BEAL_PROF_SHAPE_XGROUP; BEAL_CONE_BODY_TAP;
                 BEAL_CONE_LEG_AT_SITE];
    ALL_TAC] THEN
  DISCH_THEN(fun rsup -> DISCH_THEN(fun rq ->
    MATCH_MP_TAC(MATCH_MP BEAL_BOSE_SHEARS_EQ_OF_REALIZES (CONJ rsup rq)))) THEN
  ASM_SIMP_TAC[BEAL_LM_BOSE_IMPL_TEST; BEAL_PC_READ_SUP; BEAL_PC_READ_TAP;
               BEAL_LM_SERIES_CLAUSES; BEAL_CONE_ENV_ATOM;
               BEAL_PROF_SHAPE_XGROUP; BEAL_CONE_BODY_ADD; BEAL_CONE_BODY_TAP;
               BEAL_CONE_LEG_AT_SITE] THEN
  MATCH_MP_TAC ALWAYS_EVENTUALLY THEN REWRITE_TAC[beal_lm_query_body]);;

(* a conjunct of beal_lm_query_laws *)
let BEAL_LM_BOSE_IMPL_QUERY_FLOOR = prove
 (`!p (Lm:beal_lm) si S a b c s.
        beal_lm_local_model p Lm /\
        &0 <= s /\
        (!r. r IN beal_cone_sector_set si
             ==> beal_cone_temp r a <= beal_cone_temp r b)
        ==> beal_pc_probe_sup
              (beal_lm_query Lm si S a c s)
              (beal_pc_probe_tap (beal_lm_series Lm) si
                 (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) b) =
            beal_lm_query Lm si S b c s`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_BOSE_FLOOR_LM) THEN
  MATCH_MP_TAC BEAL_LM_BOSE_IMPL_EQ_OF_SHIFT THEN
  MAP_EVERY EXISTS_TAC
   [`beal_lm_series (Lm:beal_lm)`; `si:beal_sector`;
    `\i:(B)beal_lm_iota. beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) i)`;
    `--a:real^2`] THEN
  ASM_SIMP_TAC[BEAL_PC_PROBE_SUP; BEAL_PC_PROBE_TAP; BEAL_PC_PROBE_SHIFT_SUP;
               BEAL_PC_PROBE_SHIFT_TAP; BEAL_LM_BOSE_IMPL_SHIFT_QUERY;
               VECTOR_ADD_RINV] THEN
  MATCH_MP_TAC BEAL_BOSE_FLOOR_QUERY_FLOOR_ZERO THEN EXISTS_TAC `p:num` THEN
  ASM_SIMP_TAC[BEAL_CONE_TEMP_ZERO; BEAL_CONE_TEMP_ADD; BEAL_CONE_TEMP_NEG;
               REAL_ARITH `&0 <= y + --x <=> x <= y`]);;

(* BEAL_LM_BOSE_IMPL_QUERY_SCORE at the floor 0 *)
let BEAL_BOSE_FLOOR_QUERY_SCORE_ZERO = prove
 (`!p (Lm:beal_lm) si S c s s'.
        beal_lm_local_model p Lm /\ &0 <= s' /\ s' <= s
        ==> beal_pc_probe_le (beal_lm_query Lm si S (vec 0) c s)
                             (beal_lm_query Lm si S (vec 0) c s')`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_BOSE_FLOOR_LM) THEN
  SUBGOAL_THEN `&0 <= s` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC BEAL_LM_BOSE_IMPL_LE_OF_TEST THEN
  MAP_EVERY EXISTS_TAC
   [`beal_lm_series (Lm:beal_lm)`; `si:beal_sector`;
    `\i:(B)beal_lm_iota. beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) i)`] THEN
  ASM_SIMP_TAC[BEAL_LM_BOSE_IMPL_TAP_ZERO_LE] THEN
  W(fun (asl,w) -> MAP_EVERY (MP_TAC o PART_MATCH (rand o rator o rand)
      (ISPEC `p:num` BEAL_LM_BOSE_IMPL_REALIZES_TEST_LEG)) [rand w; lhand w]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun r -> DISCH_THEN(fun r' ->
    MATCH_MP_TAC(MATCH_MP BEAL_BOSE_SHEARS_LE_OF_REALIZES (CONJ r r')))) THEN
  ASM_SIMP_TAC[BEAL_LM_BOSE_IMPL_TEST; BEAL_LM_SERIES_CLAUSES;
               BEAL_CONE_ENV_ATOM; BEAL_PROF_SHAPE_XGROUP;
               BEAL_CONE_LEG_AT_SITE] THEN
  MATCH_MP_TAC ALWAYS_EVENTUALLY THEN REWRITE_TAC[] THEN
  X_GEN_TAC `i:(B)beal_lm_iota` THEN
  MATCH_MP_TAC BEAL_CONE_LEG_AT_SITE_MONO THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP BEAL_LM_BOSE_IMPL_QUERY_LEG_EQ th]) THEN
  MATCH_MP_TAC BEAL_LM_BOSE_IMPL_WEIGHTED_MONO THEN
  MAP_EVERY EXISTS_TAC [`p:num`; `i:(B)beal_lm_iota`] THEN
  ASM_SIMP_TAC[BEAL_LM_BOSE_IMPL_AV_SCL; REAL_EXP_MONO_LE; REAL_LE_NEG2;
               BEAL_LM_BOSE_IMPL_INT_SCL; BEAL_LM_BOSE_IMPL_SELECT;
               BEAL_CONE_PM_SCL]);;

let BEAL_LM_BOSE_IMPL_QUERY_SCORE = prove
 (`!p (Lm:beal_lm) si S a c s s'.
        beal_lm_local_model p Lm /\ &0 <= s' /\ s' <= s
        ==> beal_pc_probe_le (beal_lm_query Lm si S a c s)
                             (beal_lm_query Lm si S a c s')`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_BOSE_FLOOR_LM) THEN
  SUBGOAL_THEN `&0 <= s` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC BEAL_BOSE_FLOOR_LE_OF_SHIFT THEN
  MAP_EVERY EXISTS_TAC
   [`beal_lm_series (Lm:beal_lm)`; `si:beal_sector`;
    `\i:(B)beal_lm_iota. beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) i)`;
    `--a:real^2`] THEN
  ASM_SIMP_TAC[BEAL_BOSE_FLOOR_SHIFT_QUERY_NEG;
               BEAL_BOSE_FLOOR_QUERY_SCORE_ZERO]);;

(* a conjunct of beal_lm_query_laws *)
let BEAL_LM_BOSE_IMPL_QUERY_MONO = prove
 (`!p (Lm:beal_lm) si S a c c' s s'.
        beal_lm_local_model p Lm /\
        &0 <= s' /\
        s' <= s /\
        (!r. r IN beal_cone_sector_set si
             ==> beal_cone_temp r c <= beal_cone_temp r c')
        ==> beal_pc_probe_le (beal_lm_query Lm si S a c s)
                             (beal_lm_query Lm si S a c' s')`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_BOSE_FLOOR_LM) THEN
  MATCH_MP_TAC BEAL_PC_PROBE_LE_TRANS THEN
  EXISTS_TAC `beal_lm_query (Lm:beal_lm) si S a c s'` THEN
  ASM_SIMP_TAC[BEAL_LM_BOSE_IMPL_QUERY_SCORE] THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `S:beal_shape`;
    `a + (c - c'):real^2`; `a:real^2`; `c:real^2`; `s':real`]
   BEAL_LM_BOSE_IMPL_QUERY_FLOOR) THEN
  ASM_SIMP_TAC[BEAL_CONE_TEMP_ADD; BEAL_CONE_TEMP_SUB;
               REAL_ARITH `a + c - c' <= a <=> c <= c'`] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC BEAL_PC_PROBE_SUP_LE THEN
  ASM_SIMP_TAC[BEAL_LM_BOSE_IMPL_TAP_LE_QUERY] THEN
  MP_TAC(ISPECL
   [`beal_lm_series (Lm:beal_lm)`; `si:beal_sector`;
    `\i:(B)beal_lm_iota. beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) i)`;
    `beal_lm_query (Lm:beal_lm) si S a c' s'`; `c - c':real^2`;
    `vec 0:real^2`] BEAL_PC_PROBE_SHIFT_MONO) THEN
  ASM_SIMP_TAC[BEAL_PC_PROBE_SHIFT_ZERO; BEAL_LM_BOSE_IMPL_SHIFT_QUERY;
               BEAL_CONE_TEMP_ZERO; BEAL_CONE_TEMP_SUB; VECTOR_ADD_RID;
               VECTOR_ARITH `c' + c - c':real^2 = c`;
               REAL_ARITH `c - c' <= &0 <=> c <= c'`]);;

let BEAL_LM_BOSE_IMPL_CAP_SHIFT_QUERY = prove
 (`!p (Lm:beal_lm) si S a c s d.
        beal_lm_local_model p Lm /\ &0 <= s
        ==> beal_asym_eq beal_lm_u
              (beal_pc_probe_cap (beal_lm_series Lm) si
                 (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                 (beal_lm_query Lm si S (a + d) (c + d) s) (a + d))
              (beal_pc_probe_cap (beal_lm_series Lm) si
                 (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                 (beal_lm_query Lm si S a c s) a)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_BOSE_FLOOR_LM) THEN
  MP_TAC(ISPECL
   [`beal_lm_series (Lm:beal_lm)`; `si:beal_sector`;
    `\i:(B)beal_lm_iota. beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) i)`;
    `beal_lm_query (Lm:beal_lm) si S a c s`; `d:real^2`]
   BEAL_PC_PROBE_LEN_SHIFT) THEN
  MP_TAC(ISPECL
   [`beal_lm_series (Lm:beal_lm)`; `si:beal_sector`;
    `\i:(B)beal_lm_iota. beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) i)`;
    `beal_pc_probe_tap (beal_lm_series (Lm:beal_lm)) si
       (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) a`; `d:real^2`]
   BEAL_PC_PROBE_LEN_SHIFT) THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `S:beal_shape`; `a:real^2`;
    `c:real^2`; `s:real`; `d:real^2`] BEAL_LM_BOSE_IMPL_SHIFT_QUERY) THEN
  ASM_SIMP_TAC[BEAL_PC_PROBE_TAP; BEAL_PC_PROBE_SHIFT_TAP;
               BEAL_LM_SERIES_CLAUSES] THEN
  DISCH_THEN(K ALL_TAC) THEN REWRITE_TAC[beal_pc_probe_cap] THEN
  DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 ->
    BEAL_ASYM_ARITH_TAC[th1; th2])));;

let BEAL_LM_BOSE_IMPL_HAS_SHIFT_QUERY = prove
 (`!p (Lm:beal_lm) W si S a c s x.
        beal_lm_local_model p Lm /\ &0 <= s
        ==> (beal_pc_world_has W (beal_lm_query Lm si S a c s) x <=>
             beal_pc_world_has (beal_pc_world_shift W (--a))
               (beal_lm_query Lm si S (vec 0) (c + --a) s) x)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_BOSE_FLOOR_LM) THEN
  ASM_SIMP_TAC[GSYM BEAL_BOSE_FLOOR_SHIFT_QUERY_NEG; BEAL_PC_WORLD_HAS_SHIFT]);;

type_invention_error := false;;
