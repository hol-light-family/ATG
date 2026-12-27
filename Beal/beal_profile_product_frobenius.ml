(* ========================================================================= *)
(* Low profiles (profiles whose energy above the floor is bounded by a       *)
(* score), the values of a low raster detected by divisibility, the rasters  *)
(* of the truncated Witt shapes (final coordinate, truncation, push along    *)
(* the truncation, lifts of values, the ghost map) and the Frobenius rule:   *)
(* the q-th power of a value of the raster of f (q * r) is a value of the    *)
(* raster of f, for a power q of the residue characteristic.                 *)
(*                                                                           *)
(*   beal_lm_h_low a d f           the profile f is low: its energy above    *)
(*                                 the floor a is at most d                  *)
(* Theorems (BEAL_LM_H_...): _HAS_LOW, _HAS_LOW_CONGR (the values of a low   *)
(* raster), _MU_WITT_SUCC, _INTEGRAL_SCALE, _RASTER_PULL_FINAL (the final    *)
(* coordinate), _RASTER_PULL_TRUNC_LE (truncation), _RASTER_PUSH_TRUNC_SUCC  *)
(* (the push along the truncation), _HAS_TRUNC_LIFT, _HAS_BASE_LIFT (lifts   *)
(* of values), _HAS_RASTER_GHOST (the ghost map), _SCORE_P,                  *)
(* _HAS_RASTER_FROB (the Frobenius rule).                                    *)
(*                                                                           *)
(* Encoding (as Beal/beal_profile_product_unary.ml; the Witt shapes as       *)
(* Beal/beal_profile_shape.ml and Beal/beal_lib_witt.ml).                    *)
(* - The raster of the identity shape is beal_lm_raster Lm si Beal_shape_id  *)
(*   a f. Where the identity shape is the shape of a FAMILY argument (the    *)
(*   tap, the domain of the pull along the final coordinate) the family is   *)
(*   (\i. ring_additive_group (beal_lm_r Lm i)) (BEAL_PROF_SHAPE_ID_X turns  *)
(*   the general form                                                        *)
(*   (\i. beal_prof_shape_xgroup Beal_shape_id (beal_lm_r Lm i)) into it).   *)
(* - The truncated Witt shape of length n is Beal_shape_witt p n (p the      *)
(*   prime of the local model). The maps on the carriers: the final          *)
(*   coordinate is beal_prof_shape_unary_xf Beal_shape_id                    *)
(*   (Beal_shape_witt p (n + 1)) (Beal_shape_unary_final p n)                *)
(*   (beal_lm_r Lm i); the truncation from length n to length m, m <= n, is  *)
(*   beal_prof_shape_unary_xf (Beal_shape_witt p n) (Beal_shape_witt p m)    *)
(*   (Beal_shape_unary_trunc p m n) (beal_lm_r Lm i); the ghost map is       *)
(*   beal_prof_shape_unary_xf (Beal_shape_witt p (n + 1)) Beal_shape_id      *)
(*   (Beal_shape_unary_ghost p n) (beal_lm_r Lm i); the base of y is the     *)
(*   coordinate 0, beal_prof_shape_vec (Beal_shape_witt p (n + 1))           *)
(*   (beal_lm_r Lm j) y 0.                                                   *)
(* - Divisibility by the reduction of c in the stage ring is                 *)
(*   ring_divides (beal_lm_r Lm i) (beal_lm_red Lm i c) x (it contains the   *)
(*   typing of both sides); differences and powers are                       *)
(*   ring_sub (beal_lm_r Lm i) y x and ring_pow (beal_lm_r Lm i) x q.        *)
(* - The scalar p of the arena is                                            *)
(*   ring_of_num (beal_cone_pm_ring (beal_lm_pm Lm)) p; the logarithm in     *)
(*   BEAL_LM_H_SCORE_P is the log of a positive number for a local model     *)
(*   (BEAL_LM_AV_P_POS).                                                     *)
(* - The push of a probe is beal_pc_probe_push (series) si (family of the    *)
(*   domain) (family of the target) P f of                                   *)
(*   Beal/beal_probe_calculus_push.ml.                                       *)
(* - Equations of world values are equations of functions, as in             *)
(*   BEAL_PC_WORLD_HAS_PUSH.                                                 *)
(* - BEAL_LM_H_MU_WITT_SUCC is an equality of the density FUNCTIONS (as      *)
(*   BEAL_LM_MU_SHAPE_ID), the sum of measures being the pointwise sum of    *)
(*   the densities; it needs prime p only, not the local model.              *)
(* - The integrals of BEAL_LM_H_INTEGRAL_SCALE are                           *)
(*   beal_meas_integral_on (density) (:real).                                *)
(* - In BEAL_LM_H_HAS_TRUNC_LIFT and BEAL_LM_H_HAS_BASE_LIFT the             *)
(*   existential value y needs no typing conjunct (beal_pc_world_has gives   *)
(*   it).                                                                    *)
(* The Bose laws: the statements have the typing only                        *)
(* (beal_lm_local_model p Lm); the proof of BEAL_LM_H_INTEGRAL_SCALE cites   *)
(* BEAL_BOSE_LAWS of Beal/beal_bose_existence.ml.                            *)
(* Proofs. BEAL_LM_H_HAS_LOW: BEAL_LM_RASTER_PULL, BEAL_LM_RASTER_LE_TAP,    *)
(* BEAL_PC_WORLD_HAS_POST_TAP with a right inverse of the scaling chosen in  *)
(* the carrier, BEAL_PC_WORLD_HAS_PULL and BEAL_PC_WORLD_HAS_CONGR.          *)
(* BEAL_LM_H_HAS_LOW_CONGR: from BEAL_LM_H_HAS_LOW with                      *)
(* BEAL_PC_WORLD_HAS_SUB, BEAL_PC_WORLD_HAS_ADD. BEAL_LM_H_INTEGRAL_SCALE:   *)
(* BEAL_LM_BOSE_LAWS_MU_MUL (from BEAL_BOSE_LAWS), BEAL_MEAS_EQ_INTEGRAL     *)
(* and BEAL_MEAS_INTEGRAL_MAP_MUL. BEAL_LM_H_RASTER_PULL_FINAL and           *)
(* BEAL_LM_H_RASTER_PULL_TRUNC_LE: from BEAL_LM_H_RASTER_PULL_UNARY,         *)
(* BEAL_LM_H_RASTER_PULL_UNARY_LE with BEAL_PROF_SHAPE_FINAL_OP,             *)
(* _REFLECTS_FINAL, _TRUNC_OP. BEAL_LM_H_RASTER_PUSH_TRUNC_SUCC:             *)
(* BEAL_PC_PROBE_PUSH_EQ_OF_EXACT with BEAL_LM_H_FROBENIUS_TRUNC_SURJ,       *)
(* BEAL_LM_H_FROBENIUS_EXACT, BEAL_LM_RASTER_CAP, BEAL_LM_H_MU_WITT_SUCC,    *)
(* BEAL_LM_H_INTEGRAL_SCALE and the additivity of the integral in the        *)
(* measure, BEAL_MEAS_INTEGRAL_ADD_MEAS. BEAL_LM_H_HAS_TRUNC_LIFT:           *)
(* induction on the difference n - m with BEAL_PC_WORLD_HAS_PUSH and the     *)
(* composition of truncations, BEAL_LM_H_FROBENIUS_TRUNC_TRUNC.              *)
(* BEAL_LM_H_HAS_BASE_LIFT: from BEAL_LM_H_RASTER_PULL_FINAL at n = 0,       *)
(* BEAL_PC_WORLD_HAS_PULL and BEAL_LM_H_HAS_TRUNC_LIFT; the base slot        *)
(* through BEAL_PROF_SHAPE_VEC_CODE, _CODE_VEC, BEAL_WITT_SLOT_TRUNC,        *)
(* _SLOT_FINAL. BEAL_LM_H_HAS_RASTER_GHOST: from                             *)
(* BEAL_LM_H_RASTER_PULL_UNARY_LE with BEAL_PROF_SHAPE_GHOST_OP and          *)
(* BEAL_PC_WORLD_HAS_PULL. BEAL_LM_H_HAS_RASTER_FROB:                        *)
(* BEAL_LM_H_HAS_BASE_LIFT, BEAL_LM_H_HAS_RASTER_GHOST,                      *)
(* BEAL_LM_H_HAS_LOW_CONGR, BEAL_LM_H_SCORE_P, BEAL_PC_WORLD_HAS_POST_TAP    *)
(* with the power map, BEAL_LM_RED_NAT_CAST, BEAL_WITT_GHOST_DVD.            *)
(* Inputs: Beal/beal_profile_product_unary.ml,                               *)
(* Beal/beal_probe_calculus_push.ml, Beal/beal_profile_shape.ml (the shapes  *)
(* and maps of shapes) with Beal/beal_lib_witt.ml (the Witt vectors),        *)
(* Beal/beal_bose_existence.ml (the Bose laws).                              *)
(* The Witt facts on the codes of the carriers (prefix                       *)
(* BEAL_LM_H_FROBENIUS_: _TRUNC_SURJ, the truncation by one is onto; _EXACT, *)
(* exactness of final and truncation; _TRUNC_TRUNC, truncations compose;     *)
(* _TRUNC_ID, the truncation to the same length is the identity on the       *)
(* carrier) stand at the end of Beal/beal_profile_shape.ml.                  *)
(* Arithmetic priority: real. The natural number variables m, n, q are       *)
(* annotated in every binder.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_profile_product_unary.ml";;
needs "Beal/beal_profile_shape.ml";;
needs "Beal/beal_lib_witt.ml";;
needs "Beal/beal_probe_calculus_push.ml";;
needs "Beal/beal_bose_existence.ml";;       (* the Bose laws *)
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Low profiles.                                                             *)
(* ------------------------------------------------------------------------- *)

(* The energy of the profile above the floor is at most d                    *)
let beal_lm_h_low = new_definition
 `beal_lm_h_low (a:real) (d:real) (f:real->real) <=>
    !r. &0 < r ==> r * (f r - a) <= d`;;

let BEAL_LM_H_HAS_LOW = prove
 (`!p (Lm:beal_lm) si a d f c W x.
           beal_lm_local_model p Lm /\
           beal_prof_radial a f /\
           beal_lm_g_score Lm c d /\
           beal_lm_h_low a d f /\
           beal_pc_world_has W
           (beal_pc_probe_tap (beal_lm_series Lm) si (\i. ring_additive_group (beal_lm_r Lm i))
            (beal_cone_up a))
           x /\
           eventually (\i. !w. ring_divides (beal_lm_r Lm i) (beal_lm_red Lm i c) (x i w)) beal_lm_u
           ==> beal_pc_world_has W (beal_lm_raster Lm si Beal_shape_id a f) x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_SERIES) THEN
  SUBGOAL_THEN `&0 <= d` ASSUME_TAC THENL
 [ASM_SMT_TAC[BEAL_LM_G_SCORE_NONNEG]; ALL_TAC] THEN
  ABBREV_TAC
 `tp = beal_pc_probe_tap (beal_lm_series (Lm:beal_lm)) si
         (\i. ring_additive_group (beal_lm_r Lm i)) (beal_cone_up a)` THEN
  ABBREV_TAC
 `g = \i y. if ?z. z IN ring_carrier (beal_lm_r (Lm:beal_lm) i) /\
                  ring_mul (beal_lm_r Lm i) (beal_lm_red Lm i (c:B)) z = y
           then @z. z IN ring_carrier (beal_lm_r Lm i) /\
                    ring_mul (beal_lm_r Lm i) (beal_lm_red Lm i c) z = y
           else ring_0 (beal_lm_r Lm i)` THEN
  SUBGOAL_THEN
 `!i y. y IN ring_carrier (beal_lm_r (Lm:beal_lm) i)
        ==> (g:(B)beal_lm_iota->idx->idx) i y IN ring_carrier (beal_lm_r Lm i)`
  ASSUME_TAC THENL
 [ASM_SMT_TAC[RING_0];
  ALL_TAC] THEN
  SUBGOAL_THEN
 `beal_pc_groups (\i. ring_additive_group (beal_lm_r (Lm:beal_lm) i)) /\
  beal_pc_probe (beal_lm_series Lm) si
    (\i. ring_additive_group (beal_lm_r Lm i))
    (beal_lm_raster Lm si Beal_shape_id a f) /\
  (!i. group_homomorphism
        (ring_additive_group (beal_lm_r Lm i),
         ring_additive_group (beal_lm_r Lm i))
        (beal_lm_g_sc Lm Beal_shape_id c i))`
  STRIP_ASSUME_TAC THENL
 [MP_TAC(SPEC_ALL BEAL_LM_ASK_GROUPS) THEN
  MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `Beal_shape_id`;
                 `a:real`; `f:real->real`] BEAL_LM_RASTER_SCREEN) THEN
  MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `Beal_shape_id`; `c:B`]
    BEAL_LM_G_SC) THEN
  ASM_SIMP_TAC[BEAL_PROF_SHAPE_ID_X];
  ALL_TAC] THEN
  SUBGOAL_THEN
 `beal_pc_world_has W tp (\i w. (g:(B)beal_lm_iota->idx->idx) i ((x:beal_lm_value) i w))`
  ASSUME_TAC THENL
 [ASM_SMT_TAC[BEAL_PC_WORLD_HAS_POST_TAP; RING_ADDITIVE_GROUP];
  ALL_TAC] THEN
  SUBGOAL_THEN
 `beal_pc_probe_le
    (beal_pc_probe_pull (beal_lm_series (Lm:beal_lm)) si
       (\i. ring_additive_group (beal_lm_r Lm i))
       (\i. ring_additive_group (beal_lm_r Lm i))
       (beal_lm_raster Lm si Beal_shape_id a f) (beal_cone_up a)
       (beal_lm_g_sc Lm Beal_shape_id c)) tp`
  ASSUME_TAC THENL
 [MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `Beal_shape_id`; `a:real`;
    `a:real`; `f:real->real`; `c:B`; `d:real`] BEAL_LM_RASTER_PULL) THEN
  ASM_REWRITE_TAC[REAL_LE_REFL; BEAL_PROF_SHAPE_ID_X] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `Beal_shape_id`; `a:real`;
    `a:real`; `beal_lm_g_bend a d f`] BEAL_LM_RASTER_LE_TAP) THEN
  ASM_REWRITE_TAC[BEAL_PROF_SHAPE_ID_X] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SMT_TAC[BEAL_LM_G_RADIAL_BEND; beal_lm_g_bend; REAL_LE_RDIV_EQ; beal_lm_h_low];
  ALL_TAC] THEN
  MP_TAC(ISPECL
 [`beal_lm_series (Lm:beal_lm)`; `W:(B,(B)beal_lm_iota)beal_pc_world`;
  `si:beal_sector`; `(\i. ring_additive_group (beal_lm_r (Lm:beal_lm) i))`;
  `(\i. ring_additive_group (beal_lm_r (Lm:beal_lm) i))`;
  `beal_lm_raster (Lm:beal_lm) si Beal_shape_id a f`; `beal_cone_up a`;
  `beal_lm_g_sc (Lm:beal_lm) Beal_shape_id c`;
  `(\i w. (g:(B)beal_lm_iota->idx->idx) i ((x:beal_lm_value) i w))`]
 BEAL_PC_WORLD_HAS_PULL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN ANTS_TAC THENL
 [ASM_SIMP_TAC[BEAL_PC_WORLD_HAS_MONO];
  DISCH_TAC] THEN
  MATCH_MP_TAC BEAL_PC_WORLD_HAS_CONGR THEN
  MAP_EVERY EXISTS_TAC
 [`beal_lm_series (Lm:beal_lm)`; `si:beal_sector`;
  `(\i. ring_additive_group (beal_lm_r (Lm:beal_lm) i))`;
  `(\i w. beal_lm_g_sc (Lm:beal_lm) Beal_shape_id c i
            ((g:(B)beal_lm_iota->idx->idx) i
             ((x:beal_lm_value)
              i w)))`] THEN
  ASM_REWRITE_TAC[BEAL_LM_SERIES_CLAUSES] THEN CONJ_TAC THENL
 [MP_TAC(ISPECL
   [`beal_lm_series (Lm:beal_lm)`; `si:beal_sector`;
    `(\i. ring_additive_group (beal_lm_r (Lm:beal_lm) i))`;
    `tp:beal_lm_screen`; `W:(B,(B)beal_lm_iota)beal_pc_world`; `x:beal_lm_value`]
   BEAL_PC_PROBE_NORMAL) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[beal_pc_world_has]) THEN ASM_REWRITE_TAC[] THEN
  EXPAND_TAC "tp" THEN
  MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `Beal_shape_id`;
                 `beal_cone_up a`] BEAL_LM_SCREEN_TAP) THEN
  ASM_REWRITE_TAC[beal_lm_screen; BEAL_PROF_SHAPE_ID_X];
  ALL_TAC] THEN
  UNDISCH_TAC
 `eventually
   (\i. !w. ring_divides (beal_lm_r (Lm:beal_lm) i) (beal_lm_red Lm i c)
             ((x:beal_lm_value)
              i w))
   beal_lm_u` THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `i:(B)beal_lm_iota` THEN REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN
  X_GEN_TAC `w:(B,(B)beal_lm_iota)beal_pc_samples` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `w:(B,(B)beal_lm_iota)beal_pc_samples`) THEN
  REWRITE_TAC[ring_divides; beal_lm_g_sc; BEAL_PROF_SHAPE_ID_XOPS] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[RING_POW_1] THEN
  EXPAND_TAC "g" THEN ASM_SMT_TAC[]);;

let BEAL_LM_H_HAS_LOW_CONGR = prove
 (`!p (Lm:beal_lm) si a d f c W x y.
           beal_lm_local_model p Lm /\
           beal_prof_radial a f /\
           beal_lm_g_score Lm c d /\
           beal_lm_h_low a d f /\
           beal_pc_world_has W (beal_lm_raster Lm si Beal_shape_id a f) x /\
           beal_pc_world_has W
           (beal_pc_probe_tap (beal_lm_series Lm) si (\i. ring_additive_group (beal_lm_r Lm i))
            (beal_cone_up a))
           y /\
           eventually
           (\i. !w. ring_divides (beal_lm_r Lm i) (beal_lm_red Lm i c)
            (ring_sub (beal_lm_r Lm i) (y i w) (x i w)))
           beal_lm_u
           ==> beal_pc_world_has W (beal_lm_raster Lm si Beal_shape_id a f) y`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
 `tp = beal_pc_probe_tap (beal_lm_series (Lm:beal_lm)) si
         (\i. ring_additive_group (beal_lm_r Lm i)) (beal_cone_up a)` THEN
  SUBGOAL_THEN
 `beal_pc_probe (beal_lm_series (Lm:beal_lm)) si
    (\i. ring_additive_group (beal_lm_r Lm i)) tp /\
  beal_pc_probe (beal_lm_series Lm) si
    (\i. ring_additive_group (beal_lm_r Lm i))
    (beal_lm_raster Lm si Beal_shape_id a f) /\
  beal_pc_probe_le tp (beal_lm_raster Lm si Beal_shape_id a f)`
  STRIP_ASSUME_TAC THENL
 [EXPAND_TAC "tp" THEN
  MAP_EVERY (fun l -> MP_TAC(ISPECL
    [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `Beal_shape_id`] l))
   [BEAL_LM_SCREEN_TAP; BEAL_LM_RASTER_SCREEN; BEAL_LM_TAP_LE_RASTER] THEN
  ASM_SIMP_TAC[beal_lm_screen; BEAL_PROF_SHAPE_ID_X];
  ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_SERIES) THEN
  MP_TAC(ISPECL
 [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `a:real`; `d:real`;
  `f:real->real`; `c:B`; `W:(B,(B)beal_lm_iota)beal_pc_world`;
  `beal_pc_val_sub (\i. ring_additive_group (beal_lm_r (Lm:beal_lm) i))
     (y:beal_lm_value) x`] BEAL_LM_H_HAS_LOW) THEN
  ASM_SIMP_TAC[BEAL_PC_WORLD_HAS_SUB; BEAL_PC_WORLD_HAS_MONO] THEN ANTS_TAC THENL
 [ASM_REWRITE_TAC[beal_pc_val_sub; RING_ADDITIVE_GROUP; GSYM ring_sub];
  DISCH_TAC] THEN
  SUBGOAL_THEN
 `beal_pc_world_has W (beal_lm_raster (Lm:beal_lm) si Beal_shape_id a f)
    (beal_pc_val_add (\i. ring_additive_group (beal_lm_r Lm i))
       (beal_pc_val_sub (\i. ring_additive_group (beal_lm_r Lm i))
          (y:beal_lm_value) x) x)`
  MP_TAC THENL [ASM_SIMP_TAC[BEAL_PC_WORLD_HAS_ADD]; ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; beal_pc_val_add; beal_pc_val_sub;
            RING_ADDITIVE_GROUP] THEN
  MAP_EVERY X_GEN_TAC
 [`i:(B)beal_lm_iota`; `w:(B,(B)beal_lm_iota)beal_pc_samples`] THEN
  MATCH_MP_TAC(RING_RULE
 `!r (a:idx) b. a IN ring_carrier r /\ b IN ring_carrier r
                ==> ring_add r (ring_add r b (ring_neg r a)) a = b`) THEN
  ASM_SMT_TAC[BEAL_PC_PROBE_NORMAL; beal_pc_world_has; beal_pc_val; RING_ADDITIVE_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* Truncation lifts.                                                         *)
(* ------------------------------------------------------------------------- *)

let BEAL_LM_H_MU_WITT_SUCC = prove
 (`!p (Lm:beal_lm) si (n:num).
           prime p
           ==> beal_lm_mu_shape Lm si (Beal_shape_witt p (n + 1)) (&1) =
                 (\r. beal_lm_mu_shape Lm si (Beal_shape_witt p n) (&1) r + beal_lm_mu_shape Lm si
                  Beal_shape_id (&1 / & (p EXP n)) r)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_LM_MU_SHAPE_ID; beal_lm_mu_shape; BEAL_PROF_SHAPE_WITT;
    GSYM ADD1; SUM_CLAUSES_NUMSEG_LT]);;

let BEAL_LM_H_INTEGRAL_SCALE = prove
 (`!p (Lm:beal_lm) si a f b.
           beal_lm_local_model p Lm /\
           beal_prof_radial a f /\
           &0 < b
           ==> beal_meas_integral_on (beal_lm_mu_shape Lm si Beal_shape_id b) (:real)
                 (\r. f r - a) = beal_meas_integral_on (beal_lm_mu_shape Lm si Beal_shape_id (&1))
                 (:real) (\r. f (b * r) - a)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[BEAL_LM_MU_SHAPE_ID] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_BOSE_LAWS) THEN
  FIRST_ASSUM(MP_TAC o SPECL [`si:beal_sector`; `&1`; `b:real`] o
  MATCH_MP BEAL_LM_BOSE_LAWS_MU_MUL) THEN
  ASM_REWRITE_TAC[REAL_MUL_LID] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`b:real`; `beal_lm_mu (Lm:beal_lm) si (&1)`; `(:real)`;
               `\r:real. f r - a`] BEAL_MEAS_INTEGRAL_MAP_MUL) THEN
  ASM_REWRITE_TAC[IN_UNIV; SET_RULE `{r:real | T} = (:real)`] THEN
  ASM_SMT_TAC[BEAL_MEAS_EQ_INTEGRAL]);;

let BEAL_LM_H_RASTER_PULL_FINAL = prove
 (`!p (Lm:beal_lm) si (n:num) a f.
           beal_lm_local_model p Lm /\
           beal_prof_radial a f
           ==> (beal_pc_probe_pull (beal_lm_series Lm) si
                  (\i. ring_additive_group (beal_lm_r Lm i))
                  (\i. beal_prof_shape_xgroup (Beal_shape_witt p (n + 1)) (beal_lm_r Lm i))
                  (beal_lm_raster Lm si (Beal_shape_witt p (n + 1)) a f) (beal_cone_up a)
                  (\i. beal_prof_shape_unary_xf Beal_shape_id (Beal_shape_witt p (n + 1))
                   (Beal_shape_unary_final p n) (beal_lm_r Lm i)))
                 = (beal_lm_raster Lm si Beal_shape_id a (\r. f (inv (&p pow n) * r)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_PRIME) THEN
  MP_TAC(ISPECL
 [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `Beal_shape_id`;
  `Beal_shape_witt p (n + 1)`; `p EXP n`; `1`; `a:real`; `f:real->real`;
  `Beal_shape_unary_final p n`] BEAL_LM_H_RASTER_PULL_UNARY) THEN
  ASM_SIMP_TAC[BEAL_PROF_SHAPE_FINAL_OP; BEAL_PROF_SHAPE_REFLECTS_FINAL; EXP_LT_0; ARITH;
    PRIME_IMP_NZ; BEAL_PROF_SHAPE_ID_X; REAL_OF_NUM_POW; real_div; REAL_MUL_LID]);;

let BEAL_LM_H_RASTER_PULL_TRUNC_LE = prove
 (`!p (Lm:beal_lm) si (m:num) (n:num) a f.
           beal_lm_local_model p Lm /\
           beal_prof_radial a f /\
           m <= n
           ==> beal_pc_probe_le
                 (beal_pc_probe_pull (beal_lm_series Lm) si
                  (\i. beal_prof_shape_xgroup (Beal_shape_witt p n) (beal_lm_r Lm i))
                  (\i. beal_prof_shape_xgroup (Beal_shape_witt p m) (beal_lm_r Lm i))
                  (beal_lm_raster Lm si (Beal_shape_witt p m) a f) (beal_cone_up a)
                  (\i. beal_prof_shape_unary_xf (Beal_shape_witt p n) (Beal_shape_witt p m)
                   (Beal_shape_unary_trunc p m n) (beal_lm_r Lm i)))
                 (beal_lm_raster Lm si (Beal_shape_witt p n) a f)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_PRIME) THEN
  MP_TAC(ISPECL
 [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `Beal_shape_witt p n`;
  `Beal_shape_witt p m`; `1`; `1`; `a:real`; `f:real->real`;
  `Beal_shape_unary_trunc p m n`] BEAL_LM_H_RASTER_PULL_UNARY_LE) THEN
  ASM_SIMP_TAC[BEAL_PROF_SHAPE_TRUNC_OP; ARITH; REAL_DIV_1; REAL_MUL_LID; ETA_AX]);;

let BEAL_LM_H_RASTER_PUSH_TRUNC_SUCC = prove
 (`!p (Lm:beal_lm) si (n:num) a f.
           beal_lm_local_model p Lm /\
           beal_prof_radial a f
           ==> (beal_pc_probe_push (beal_lm_series Lm) si
                  (\i. beal_prof_shape_xgroup (Beal_shape_witt p (n + 1)) (beal_lm_r Lm i))
                  (\i. beal_prof_shape_xgroup (Beal_shape_witt p n) (beal_lm_r Lm i))
                  (beal_lm_raster Lm si (Beal_shape_witt p (n + 1)) a f)
                  (\i. beal_prof_shape_unary_xf (Beal_shape_witt p (n + 1)) (Beal_shape_witt p n)
                   (Beal_shape_unary_trunc p n (n + 1)) (beal_lm_r Lm i)))
                 = (beal_lm_raster Lm si (Beal_shape_witt p n) a f)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_PRIME) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_SERIES) THEN
  MATCH_MP_TAC BEAL_PC_PROBE_PUSH_EQ_OF_EXACT THEN
  MAP_EVERY EXISTS_TAC
   [`\i. ring_additive_group (beal_lm_r (Lm:beal_lm) i)`;
    `\i. beal_prof_shape_unary_xf Beal_shape_id (Beal_shape_witt p (n + 1))
           (Beal_shape_unary_final p n) (beal_lm_r (Lm:beal_lm) i)`;
    `beal_cone_up a`] THEN
  ASM_REWRITE_TAC[BEAL_PROF_SHAPE_XGROUP; RING_ADDITIVE_GROUP;
                  BEAL_LM_SERIES_CLAUSES] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_LM_RASTER_SCREEN];
    ASM_SIMP_TAC[BEAL_LM_RASTER_SCREEN];
    ASM_SIMP_TAC[BEAL_LM_ASK_GROUPS];
    ASM_SMT_TAC[BEAL_PROF_SHAPE_UNARY_XF; BEAL_PROF_SHAPE_TRUNC_OP];
    ASM_SMT_TAC[BEAL_PROF_SHAPE_UNARY_XF; BEAL_PROF_SHAPE_FINAL_OP; BEAL_PROF_SHAPE_ID_X];
    ASM_SMT_TAC[BEAL_LM_H_FROBENIUS_TRUNC_SURJ];
    ASM_SMT_TAC[BEAL_LM_H_FROBENIUS_EXACT];
    ASM_SIMP_TAC[BEAL_LM_TAP_LE_RASTER];
    ASM_SMT_TAC[BEAL_LM_H_RASTER_PULL_TRUNC_LE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_LM_H_RASTER_PULL_FINAL] THEN
  SUBGOAL_THEN `&0 < inv(&p pow n)` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_INV_EQ; REAL_POW_LT; PRIME_IMP_NZ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `Beal_shape_id`;
                 `a:real`; `\r:real. (f:real->real) (inv (&p pow n) * r)`]
        BEAL_LM_RASTER_CAP) THEN
  MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `Beal_shape_witt p n`;
                 `a:real`; `f:real->real`] BEAL_LM_RASTER_CAP) THEN
  MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `si:beal_sector`;
                 `Beal_shape_witt p (n + 1)`; `a:real`; `f:real->real`]
        BEAL_LM_RASTER_CAP) THEN
  ASM_SIMP_TAC[BEAL_PROF_SHAPE_ID_X; BEAL_PROF_RADIAL_DILATE] THEN
  SUBGOAL_THEN
   `beal_meas_integral_on
      (beal_lm_mu_shape (Lm:beal_lm) si (Beal_shape_witt p (n + 1)) (&1))
      (:real) (\r. f r - a) =
    beal_meas_integral_on (beal_lm_mu_shape Lm si (Beal_shape_witt p n) (&1))
      (:real) (\r. f r - a) +
    beal_meas_integral_on (beal_lm_mu_shape Lm si Beal_shape_id (&1))
      (:real) (\r. f (inv (&p pow n) * r) - a)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[BEAL_LM_H_MU_WITT_SUCC] THEN
    MP_TAC(ISPECL
     [`beal_lm_mu_shape (Lm:beal_lm) si (Beal_shape_witt p n) (&1)`;
      `beal_lm_mu_shape (Lm:beal_lm) si Beal_shape_id (&1 / &(p EXP n))`;
      `(:real)`; `\r:real. (f:real->real) r - a`]
     BEAL_MEAS_INTEGRAL_ADD_MEAS) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[BEAL_LM_G_INTEGRABLE_BASE; BEAL_LM_G_SPECTRUM_MU_SHAPE];
      DISCH_THEN SUBST1_TAC] THEN
    AP_TERM_TAC THEN
    MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `a:real`;
                   `f:real->real`; `&1 / &(p EXP n)`]
          BEAL_LM_H_INTEGRAL_SCALE) THEN
    ASM_SIMP_TAC[real_div; REAL_MUL_LID; GSYM REAL_OF_NUM_POW];
    ALL_TAC] THEN
  REPEAT DISCH_TAC THEN BEAL_LM_G_COMPLETE_ASYM_TAC);;

let BEAL_LM_H_HAS_TRUNC_LIFT = prove
 (`!p (Lm:beal_lm) si (m:num) (n:num) a f W x.
           beal_lm_local_model p Lm /\
           beal_prof_radial a f /\
           beal_pc_world_has W (beal_lm_raster Lm si (Beal_shape_witt p m) a f) x /\
           m <= n
           ==> ?y. beal_pc_world_has W (beal_lm_raster Lm si (Beal_shape_witt p n) a f) y /\
                 (\j w. beal_prof_shape_unary_xf (Beal_shape_witt p n) (Beal_shape_witt p m)
                  (Beal_shape_unary_trunc p m n) (beal_lm_r Lm j) (y j w))
                 = x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_PRIME) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_SERIES) THEN
  SUBGOAL_THEN
   `!(k:num) z. beal_pc_world_has (W:(B,(B)beal_lm_iota)beal_pc_world)
            (beal_lm_raster Lm si (Beal_shape_witt p k) a f) z
          ==> beal_pc_val
                (\i. beal_prof_shape_x (Beal_shape_witt p k) (beal_lm_r Lm i)) z`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[beal_pc_world_has] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`beal_lm_series (Lm:beal_lm)`; `si:beal_sector`;
      `\i. beal_prof_shape_xgroup (Beal_shape_witt p k) (beal_lm_r (Lm:beal_lm) i)`;
      `beal_lm_raster (Lm:beal_lm) si (Beal_shape_witt p k) a f`;
      `W:(B,(B)beal_lm_iota)beal_pc_world`; `z:beal_lm_value`] BEAL_PC_PROBE_NORMAL) THEN
    ASM_REWRITE_TAC[BEAL_PROF_SHAPE_XGROUP] THEN ASM_SMT_TAC[BEAL_LM_RASTER_SCREEN];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `k:num` SUBST1_TAC o
    GEN_REWRITE_RULE I [LE_EXISTS]) THEN
  SPEC_TAC(`k:num`,`k:num`) THEN INDUCT_TAC THENL
   [ASM_SMT_TAC[BEAL_LM_H_FROBENIUS_TRUNC_ID; beal_pc_val];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `y0:beal_lm_value` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[ARITH_RULE `m + SUC k = (m + k) + 1`] THEN
  MP_TAC(ISPECL
   [`beal_lm_series (Lm:beal_lm)`; `W:(B,(B)beal_lm_iota)beal_pc_world`;
    `si:beal_sector`;
    `\i. beal_prof_shape_xgroup (Beal_shape_witt p ((m + k) + 1))
           (beal_lm_r (Lm:beal_lm) i)`;
    `\i. beal_prof_shape_xgroup (Beal_shape_witt p (m + k))
           (beal_lm_r (Lm:beal_lm) i)`;
    `beal_lm_raster (Lm:beal_lm) si (Beal_shape_witt p ((m + k) + 1)) a f`;
    `\i. beal_prof_shape_unary_xf (Beal_shape_witt p ((m + k) + 1))
           (Beal_shape_witt p (m + k))
           (Beal_shape_unary_trunc p (m + k) ((m + k) + 1))
           (beal_lm_r (Lm:beal_lm) i)`; `y0:beal_lm_value`] BEAL_PC_WORLD_HAS_PUSH) THEN
  REWRITE_TAC[BEAL_PROF_SHAPE_XGROUP] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[BEAL_LM_RASTER_SCREEN];
      ASM_SIMP_TAC[BEAL_LM_QUERY_GROUPS];
      GEN_TAC THEN
      MP_TAC(ISPECL [`1`; `1`; `Beal_shape_witt p ((m + k) + 1)`;
                     `Beal_shape_witt p (m + k)`;
                     `Beal_shape_unary_trunc p (m + k) ((m + k) + 1)`;
                     `beal_lm_r (Lm:beal_lm) i`] BEAL_PROF_SHAPE_UNARY_XF) THEN
      ASM_SIMP_TAC[BEAL_PROF_SHAPE_TRUNC_OP; ARITH_RULE `(n:num) <= n + 1`];
      ASM_SMT_TAC[BEAL_LM_H_FROBENIUS_TRUNC_SURJ]];
    ALL_TAC] THEN
  ASM_SMT_TAC[beal_pc_val; BEAL_LM_H_FROBENIUS_TRUNC_TRUNC; BEAL_LM_H_RASTER_PUSH_TRUNC_SUCC]);;

let BEAL_LM_H_HAS_BASE_LIFT = prove
 (`!p (Lm:beal_lm) si (n:num) a f W x.
           beal_lm_local_model p Lm /\
           beal_prof_radial a f /\
           beal_pc_world_has W (beal_lm_raster Lm si Beal_shape_id a f) x
           ==> ?y. beal_pc_world_has W (beal_lm_raster Lm si (Beal_shape_witt p (n + 1)) a f) y /\
                 (\j w. beal_prof_shape_vec (Beal_shape_witt p (n + 1)) (beal_lm_r Lm j) (y j w) 0)
                 = x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_PRIME) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_SERIES) THEN
  MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `0`; `a:real`;
               `f:real->real`] BEAL_LM_H_RASTER_PULL_FINAL) THEN
  ASM_REWRITE_TAC[real_pow; REAL_INV_1; REAL_MUL_LID; ETA_AX] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
 [`beal_lm_series (Lm:beal_lm)`; `W:(B,(B)beal_lm_iota)beal_pc_world`;
  `si:beal_sector`; `(\i. ring_additive_group (beal_lm_r (Lm:beal_lm) i))`;
  `(\i. beal_prof_shape_xgroup (Beal_shape_witt p (0 + 1))
          (beal_lm_r (Lm:beal_lm) i))`;
  `beal_lm_raster (Lm:beal_lm) si (Beal_shape_witt p (0 + 1)) a f`;
  `beal_cone_up a`;
  `(\i. beal_prof_shape_unary_xf Beal_shape_id (Beal_shape_witt p (0 + 1))
          (Beal_shape_unary_final p 0) (beal_lm_r (Lm:beal_lm) i))`; `x:beal_lm_value`]
 BEAL_PC_WORLD_HAS_PULL) THEN
  ANTS_TAC THENL
 [ASM_SMT_TAC[BEAL_LM_ASK_GROUPS; BEAL_LM_RASTER_SCREEN; BEAL_PROF_SHAPE_UNARY_XF;
   BEAL_PROF_SHAPE_FINAL_OP; BEAL_PROF_SHAPE_ID_X];
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2)] THEN
  MP_TAC(ISPECL
 [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `0 + 1`; `n + 1`; `a:real`;
  `f:real->real`; `W:(B,(B)beal_lm_iota)beal_pc_world`;
  `(\i w. beal_prof_shape_unary_xf Beal_shape_id (Beal_shape_witt p (0 + 1))
            (Beal_shape_unary_final p 0) (beal_lm_r (Lm:beal_lm) i)
            ((x:beal_lm_value)
             i w))`]
 BEAL_LM_H_HAS_TRUNC_LIFT) THEN
  ASM_REWRITE_TAC[ARITH_RULE `0 + 1 <= n + 1`] THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `y:beal_lm_value` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[FUN_EQ_THM] THEN
  MAP_EVERY X_GEN_TAC
 [`j:(B)beal_lm_iota`; `w:(B,(B)beal_lm_iota)beal_pc_samples`] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [FUN_EQ_THM]) THEN
  DISCH_THEN(MP_TAC o SPEC `j:(B)beal_lm_iota`) THEN
  REWRITE_TAC[FUN_EQ_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `w:(B,(B)beal_lm_iota)beal_pc_samples`) THEN
  REWRITE_TAC[beal_prof_shape_unary_xf] THEN
  DISCH_THEN(MP_TAC o AP_TERM
 `\c. beal_prof_shape_vec (Beal_shape_witt p (0 + 1))
        (beal_lm_r (Lm:beal_lm) j) c 0`) THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
 `(y:beal_lm_value) j w IN
  beal_prof_shape_x (Beal_shape_witt p (n + 1)) (beal_lm_r (Lm:beal_lm) j) /\
  (x:beal_lm_value) j w IN
  beal_prof_shape_x Beal_shape_id (beal_lm_r Lm j)`
  STRIP_ASSUME_TAC THENL
 [ASM_SMT_TAC[BEAL_PC_PROBE_NORMAL; BEAL_LM_RASTER_SCREEN; beal_pc_world_has; beal_pc_val;
   BEAL_PROF_SHAPE_XGROUP];
  ALL_TAC] THEN
  SUBGOAL_THEN
 `beal_prof_shape_unary_f (Beal_shape_unary_trunc p (0 + 1) (n + 1))
    (beal_lm_r (Lm:beal_lm) j)
    (beal_prof_shape_vec (Beal_shape_witt p (n + 1)) (beal_lm_r Lm j)
       ((y:beal_lm_value) j w))
  IN group_carrier
      (beal_prof_shape_group (Beal_shape_witt p (0 + 1)) (beal_lm_r Lm j)) /\
  beal_prof_shape_unary_f (Beal_shape_unary_final p 0) (beal_lm_r Lm j)
    (beal_prof_shape_vec Beal_shape_id (beal_lm_r Lm j)
       ((x:beal_lm_value) j w))
  IN group_carrier
      (beal_prof_shape_group (Beal_shape_witt p (0 + 1)) (beal_lm_r Lm j))`
  STRIP_ASSUME_TAC THENL
 [CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`1`; `1`; `Beal_shape_witt p (n + 1)`; `Beal_shape_witt p (0 + 1)`;
      `Beal_shape_unary_trunc p (0 + 1) (n + 1)`;
      `beal_lm_r (Lm:beal_lm) j`] BEAL_PROF_SHAPE_UNARY_F) THEN
    ASM_SIMP_TAC[BEAL_PROF_SHAPE_TRUNC_OP; ARITH_RULE `0 + 1 <= n + 1`];
    MP_TAC(ISPECL
     [`p EXP 0`; `1`; `Beal_shape_id`; `Beal_shape_witt p (0 + 1)`;
      `Beal_shape_unary_final p 0`;
      `beal_lm_r (Lm:beal_lm) j`] BEAL_PROF_SHAPE_UNARY_F) THEN
    ASM_SIMP_TAC[BEAL_PROF_SHAPE_FINAL_OP]] THEN
  ASM_SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE; BEAL_PROF_SHAPE_CODE_VEC];
  ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_PROF_SHAPE_VEC_CODE; beal_prof_shape_unary_f; BEAL_WITT_SLOT_FINAL;
    BEAL_WITT_SLOT_TRUNC; ARITH_RULE `0 < 0 + 1`; BEAL_PROF_SHAPE_ID_X]);;

let BEAL_LM_H_HAS_RASTER_GHOST = prove
 (`!p (Lm:beal_lm) si (n:num) a f W x.
           beal_lm_local_model p Lm /\
           beal_prof_radial a f /\
           beal_pc_world_has W
           (beal_lm_raster Lm si (Beal_shape_witt p (n + 1)) a (\r. f (& (p EXP n) * r))) x
           ==> beal_pc_world_has W (beal_lm_raster Lm si Beal_shape_id a f)
                 (\j w. beal_prof_shape_unary_xf (Beal_shape_witt p (n + 1)) Beal_shape_id
                  (Beal_shape_unary_ghost p n) (beal_lm_r Lm j) (x j w))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_PRIME) THEN
  MP_TAC(ISPECL
 [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `Beal_shape_witt p (n + 1)`;
  `Beal_shape_id`; `1`; `p EXP n`; `a:real`; `f:real->real`;
  `Beal_shape_unary_ghost p n`] BEAL_LM_H_RASTER_PULL_UNARY_LE) THEN
  ASM_SIMP_TAC[BEAL_PROF_SHAPE_GHOST_OP; EXP_LT_0; ARITH; PRIME_IMP_NZ; REAL_DIV_1;
    beal_pc_probe_le] THEN
  DISCH_THEN(MP_TAC o SPECL
 [`W:(B,(B)beal_lm_iota)beal_pc_world`; `x:beal_lm_value`]) THEN
  ASM_SMT_TAC[beal_pc_world_has; BEAL_PC_WORLD_HAS_PULL; BEAL_LM_SERIES; BEAL_LM_QUERY_GROUPS;
    BEAL_LM_RASTER_SCREEN; BEAL_PROF_SHAPE_UNARY_XF; BEAL_PROF_SHAPE_GHOST_OP]);;

(* ------------------------------------------------------------------------- *)
(* The Frobenius rule.                                                       *)
(* ------------------------------------------------------------------------- *)

let BEAL_LM_H_SCORE_P = prove
 (`!p (Lm:beal_lm).
           beal_lm_local_model p Lm
           ==> beal_lm_g_score Lm (ring_of_num (beal_cone_pm_ring (beal_lm_pm Lm)) p)
                 (--log
                  (beal_cone_pm_av (beal_lm_pm Lm)
                   (ring_of_num (beal_cone_pm_ring (beal_lm_pm Lm)) p)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_lm_g_score; REAL_NEG_NEG] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_AV_P_POS) THEN
  ASM_SIMP_TAC[EXP_LOG] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_LM_O_SUBRING) THEN
  REWRITE_TAC[subring_of] THEN STRIP_TAC THEN
  SPEC_TAC(`p:num`,`n:num`) THEN INDUCT_TAC THEN
  ASM_SIMP_TAC[ring_of_num]);;

let BEAL_LM_H_HAS_RASTER_FROB = prove
 (`!p (Lm:beal_lm) si a f (q:num) W x.
           beal_lm_local_model p Lm /\
           beal_prof_radial a f /\
           beal_lm_h_low a
           (--log
            (beal_cone_pm_av (beal_lm_pm Lm) (ring_of_num (beal_cone_pm_ring (beal_lm_pm Lm)) p)))
           f /\
           (?n:num. q = p EXP n) /\
           beal_pc_world_has W (beal_lm_raster Lm si Beal_shape_id a (\r. f (&q * r))) x
           ==> beal_pc_world_has W (beal_lm_raster Lm si Beal_shape_id a f)
                 (\i w. ring_pow (beal_lm_r Lm i) (x i w) q)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_PRIME) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_SERIES) THEN
  SUBGOAL_THEN `beal_prof_radial a (\r. f (&(p EXP n) * r))` ASSUME_TAC THENL
 [ASM_SIMP_TAC[BEAL_PROF_RADIAL_DILATE; REAL_OF_NUM_LT; EXP_LT_0; PRIME_IMP_NZ];
  ALL_TAC] THEN
  MP_TAC(ISPECL
 [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `n:num`; `a:real`;
  `(\r. f (&(p EXP n) * r)):real->real`;
  `W:(B,(B)beal_lm_iota)beal_pc_world`; `x:beal_lm_value`] BEAL_LM_H_HAS_BASE_LIFT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:beal_lm_value`
 (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
  MATCH_MP_TAC BEAL_LM_H_HAS_LOW_CONGR THEN
  MAP_EVERY EXISTS_TAC
 [`p:num`;
  `--log(beal_cone_pm_av (beal_lm_pm (Lm:beal_lm))
          (ring_of_num (beal_cone_pm_ring (beal_lm_pm Lm)) p))`;
  `ring_of_num (beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm))) p`;
  `(\j w. beal_prof_shape_unary_xf (Beal_shape_witt p (n + 1)) Beal_shape_id
            (Beal_shape_unary_ghost p n) (beal_lm_r (Lm:beal_lm) j)
            ((y:beal_lm_value)
             j w))`] THEN
  ASM_SIMP_TAC[BEAL_LM_H_SCORE_P; BEAL_LM_H_HAS_RASTER_GHOST] THEN CONJ_TAC THENL
 [MP_TAC(ISPECL
   [`beal_lm_series (Lm:beal_lm)`; `W:(B,(B)beal_lm_iota)beal_pc_world`;
    `si:beal_sector`; `(\i. ring_additive_group (beal_lm_r (Lm:beal_lm) i))`;
    `(\i. ring_additive_group (beal_lm_r (Lm:beal_lm) i))`; `beal_cone_up a`;
    `(\j w. beal_prof_shape_vec (Beal_shape_witt p (n + 1))
              (beal_lm_r (Lm:beal_lm) j)
              ((y:beal_lm_value)
               j w) 0)`;
    `(\i c. ring_pow (beal_lm_r (Lm:beal_lm) i) c (p EXP n))`]
   BEAL_PC_WORLD_HAS_POST_TAP) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[RING_ADDITIVE_GROUP; RING_POW] THEN
  MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `Beal_shape_id`]
    BEAL_LM_QUERY_GROUPS) THEN
  ASM_REWRITE_TAC[BEAL_PROF_SHAPE_ID_X] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC BEAL_PC_WORLD_HAS_MONO THEN
  EXISTS_TAC
   `beal_lm_raster (Lm:beal_lm) si Beal_shape_id a
      (\r. f (&(p EXP n) * r))` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `Beal_shape_id`;
                 `a:real`; `(\r. f (&(p EXP n) * r)):real->real`]
    BEAL_LM_TAP_LE_RASTER) THEN
  ASM_REWRITE_TAC[BEAL_PROF_SHAPE_ID_X];
  MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `i:(B)beal_lm_iota` THEN
  REWRITE_TAC[] THEN X_GEN_TAC `w:(B,(B)beal_lm_iota)beal_pc_samples` THEN
  ASM_SIMP_TAC[BEAL_LM_RED_NAT_CAST; beal_prof_shape_unary_xf; beal_prof_shape_code;
    beal_prof_shape_unary_f] THEN
  MATCH_MP_TAC BEAL_WITT_GHOST_DVD THEN ASM_SMT_TAC[BEAL_PROF_SHAPE_VEC_IN_CARRIER;
    BEAL_PC_PROBE_NORMAL; BEAL_LM_RASTER_SCREEN; beal_pc_world_has; beal_pc_val;
    BEAL_PROF_SHAPE_XGROUP]]);;

type_invention_error := false;;
