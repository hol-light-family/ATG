(* ========================================================================= *)
(* The profile rule for a bilinear map of shapes: the product of a value of  *)
(* a raster on the sector si with a value of a raster on sj is a value of    *)
(* the layer of a cut on the profile bounded by the energy inequality; first *)
(* one term of the localized product, then lower semicontinuous inputs, then *)
(* the reading inequality for measurable inputs.                             *)
(*                                                                           *)
(*   beal_lm_h_scale Lm S c x      the value x scaled by the reduction of c  *)
(*   beal_lm_h_product Lm S S' S'' be x y                                    *)
(*                                 the pointwise product of two values under *)
(*                                 the bilinear map be                       *)
(* Theorems: BEAL_LM_H_INPUT, BEAL_LM_H_OUTPUT, BEAL_LM_H_TERM (one term of  *)
(* the localized product), BEAL_LM_H_LOCAL_TERM, BEAL_LM_H_TAP_LE,           *)
(* BEAL_LM_H_PRODUCT_LSC (lower semicontinuous inputs),                      *)
(* BEAL_LM_H_READ_PRODUCT_LE (the bilinear profile rule for measurable       *)
(* inputs).                                                                  *)
(*                                                                           *)
(* Encoding (as Beal/beal_profile_raster_laws.ml and the three product files *)
(* below).                                                                   *)
(* - The three shapes of a bilinear map are S, S', S''; that be is bilinear  *)
(*   between them is beal_prof_shape_bilin S S' S'' be, with the map         *)
(*   beal_prof_shape_bilin_xf S S' S'' be (beal_lm_r Lm i) on the carriers   *)
(*   (the letters of BEAL_SM_HAS_VIEW_BILIN in Beal/beal_profile_laws.ml).   *)
(* - beal_lm_h_scale and beal_lm_h_product are constants on world values     *)
(*   with the unfoldings beal_lm_h_scale (definition), BEAL_LM_H_PRODUCT:    *)
(*     beal_lm_h_scale Lm S c x = (\i w. beal_lm_g_sc Lm S c i (x i w))      *)
(*     beal_lm_h_product Lm S S' S'' be x y =                                *)
(*       (\i w. beal_prof_shape_bilin_xf S S' S'' be (beal_lm_r Lm i)        *)
(*                (x i w) (y i w))                                           *)
(*   and they keep typed values typed (BEAL_LM_H_SCALE_VAL, _PRODUCT_VAL).   *)
(* - The cut D:beal_cut has the sectors beal_cut_i D, beal_cut_j D; the      *)
(*   layer of the cut is beal_lm_layer Lm D S'' a h, a screen on             *)
(*   beal_cut_i D; the order of sectors is beal_cone_sector_le si sj; a      *)
(*   slope r of a sector is r IN beal_cone_sector_set si; a site is          *)
(*   j:real^2.                                                               *)
(* - A pair z has beal_lm_h_pair si sj (beal_cut_j D) z; a finite set M of   *)
(*   pairs has FINITE M and the validity of its members.                     *)
(* - beal_prof_rise b v s is a function real->real; a band s has             *)
(*   beal_prof_is_band s; the energy inequality is beal_prof_energy_le.      *)
(* - BEAL_LM_H_READ_PRODUCT_LE: the environments are a family A with         *)
(*   beal_pc_envs A; an input is x:(B)beal_lm_iota->idx->idx with            *)
(*   !i w. w IN beal_cone_env_carrier (A i) ==> x i w IN                     *)
(*   beal_prof_shape_x S (beal_lm_r Lm i) (the form of                       *)
(*   BEAL_SM_WINDOW_LAWS_INTERP_VIEW); that it is eventually typed is        *)
(*   eventually (\i. beal_cone_env_typed (A i) si (x i)) beal_lm_u; its      *)
(*   reading is beal_pc_probe_read (series) si (family) A P x; the order and *)
(*   the sup of readings are beal_pc_read_le, beal_pc_read_sup.              *)
(* - The world W carries no hypothesis: every statement has a hypothesis     *)
(*   beal_pc_world_has W .. x, which makes W a world and x typed (screens    *)
(*   are normalized), and the conclusions are normalized.                    *)
(* The Bose laws: the statements have the typing only                        *)
(* (beal_lm_local_model p Lm); the proofs of BEAL_LM_H_INPUT,                *)
(* BEAL_LM_H_OUTPUT and BEAL_LM_H_TERM cite BEAL_BOSE_LAWS of                *)
(* Beal/beal_bose_existence.ml.                                              *)
(* Proofs. BEAL_LM_H_TAP_LE: BEAL_PC_PROBE_TAP_MONO, BEAL_LM_TAP_LE_RASTER.  *)
(* BEAL_LM_H_INPUT: the query laws BEAL_LM_QUERY_LAWS_RES_QUERY,             *)
(* _QUERY_MONO (from BEAL_BOSE_LAWS) and BEAL_PC_WORLD_HAS_RES.              *)
(* BEAL_LM_H_OUTPUT: BEAL_LM_LAYER_PULL, BEAL_PC_WORLD_HAS_PULL,             *)
(* BEAL_PC_PROBE_FOCUS_LE_IFF, the query laws                                *)
(* BEAL_LM_QUERY_LAWS_TAP_LE_QUERY, _RES_QUERY, _QUERY_MONO,                 *)
(* BEAL_LM_RASTER_LINE, BEAL_LM_RASTER_MONO; the profile inequality is real  *)
(* arithmetic. BEAL_LM_H_TERM: BEAL_LM_QUERY_LAWS_HAS_QUERY_BILIN,           *)
(* BEAL_LM_H_INPUT, BEAL_LM_H_OUTPUT, BEAL_LM_G_SCORE_MUL,                   *)
(* BEAL_PC_WORLD_HAS_CONGR with BEAL_LM_EVENTUALLY_MEM_S, BEAL_LM_RED_MUL    *)
(* and the scale laws of the bilinear map (BEAL_LM_H_BINARY_SCALE_BILIN).    *)
(* BEAL_LM_H_LOCAL_TERM: BEAL_LM_H_LOCALIZE twice, BEAL_PC_WORLD_HAS_ADD     *)
(* with the additivity of the bilinear map (BEAL_LM_H_BINARY_PRODUCT_ADD).   *)
(* BEAL_LM_H_PRODUCT_LSC: BEAL_PC_WORLD_HAS_OF_APPROX,                       *)
(* BEAL_LM_G_APPROX_OF_LOCAL, BEAL_LM_H_FINITE_MENU, BEAL_LM_H_LOCAL_TERM,   *)
(* BEAL_LM_LAYER_CONST, _LAYER_SUP, _LAYER_RAISE, _LAYER_DEFECT.             *)
(* BEAL_LM_H_READ_PRODUCT_LE: BEAL_PC_READ_LE_IFF_UB_ZERO,                   *)
(* BEAL_PC_READ_UB_OF_APPROX, BEAL_LM_G_EXISTS_LSC, BEAL_PC_PROBE_READ_UB,   *)
(* BEAL_PC_WORLD_SEES_READ, BEAL_LM_H_PRODUCT_LSC, BEAL_LM_RASTER_DEFECT.    *)
(* Inputs: Beal/beal_profile_product_separation.ml (through it the           *)
(* localization and the energy inequality); Beal/beal_bose_existence.ml      *)
(* (the Bose laws).                                                          *)
(* Lemmas (prefix BEAL_LM_H_BINARY_): _SCALE_BILIN (on the codes: the        *)
(* scaling by                                                                *)
(* c * d of a bilinear value is the bilinear value of the scalings by c and  *)
(* by d), _PRODUCT_ADD (the product of typed values is additive in each      *)
(* argument, as an equation of functions), _SEES_VAL (a value that a world   *)
(* sees through a read is typed).                                            *)
(* Arithmetic priority: real. No natural number variable occurs.             *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_profile_product_separation.ml";;
needs "Beal/beal_bose_existence.ml";;       (* the Bose laws *)
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Scaled values and products of values.                                     *)
(* ------------------------------------------------------------------------- *)

(* The value scaled by the reduction of c                                    *)
let beal_lm_h_scale = new_definition
 `beal_lm_h_scale (Lm:beal_lm) (S:beal_shape) (c:B)
                 (x:beal_lm_value) =
    \i w. beal_lm_g_sc Lm S c i (x i w)`;;

(* The pointwise product of two values under a bilinear map                  *)
let beal_lm_h_product = new_definition
 `beal_lm_h_product (Lm:beal_lm) (S:beal_shape) (S':beal_shape)
                   (S'':beal_shape) (be:beal_shape_bilin)
                   (x:beal_lm_value)
                   (y:beal_lm_value) =
    \i w. beal_prof_shape_bilin_xf S S' S'' be (beal_lm_r Lm i)
            (x i w) (y i w)`;;

(* the unfolding of beal_lm_h_product                                        *)
let BEAL_LM_H_PRODUCT = prove
 (`!(Lm:beal_lm) S S' S'' be x y.
           beal_lm_h_product Lm S S' S'' be x y =
           (\i w. beal_prof_shape_bilin_xf S S' S'' be (beal_lm_r Lm i) (x i w) (y i w))`,
  REWRITE_TAC[beal_lm_h_product]);;

(* a scaled typed value is typed                                             *)
let BEAL_LM_H_SCALE_VAL = prove
 (`!p (Lm:beal_lm) S c x.
           beal_lm_local_model p Lm /\
           beal_pc_val (\i. beal_prof_shape_x S (beal_lm_r Lm i)) x
           ==> beal_pc_val (\i. beal_prof_shape_x S (beal_lm_r Lm i)) (beal_lm_h_scale Lm S c x)`,
  REWRITE_TAC[beal_lm_h_scale; beal_pc_val] THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_LM_G_SC) THEN
  ASM_SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE; BEAL_PROF_SHAPE_XGROUP]);;

(* the product of typed values is typed                                      *)
let BEAL_LM_H_PRODUCT_VAL = prove
 (`!(Lm:beal_lm) S S' S'' be x y.
           beal_prof_shape_bilin S S' S'' be /\
           beal_pc_val (\i. beal_prof_shape_x S (beal_lm_r Lm i)) x /\
           beal_pc_val (\i. beal_prof_shape_x S' (beal_lm_r Lm i)) y
           ==> beal_pc_val (\i. beal_prof_shape_x S'' (beal_lm_r Lm i))
                 (beal_lm_h_product Lm S S' S'' be x y)`,
  SIMP_TAC[beal_lm_h_product; beal_pc_val; BEAL_PROF_SHAPE_BILIN_XF_IN]);;

(* ------------------------------------------------------------------------- *)
(* One term of the localized product.                                        *)
(* ------------------------------------------------------------------------- *)

let BEAL_LM_H_INPUT = prove
 (`!p (Lm:beal_lm) si sj S W b u t (j:real^2) x.
           beal_lm_local_model p Lm /\
           beal_cone_sector_le si sj /\
           &0 <= t /\
           (!r. r IN beal_cone_sector_set si ==> beal_cone_temp r j <= u) /\
           beal_pc_world_has W (beal_lm_g_q Lm si S b u t) x
           ==> beal_pc_world_has W (beal_lm_query Lm sj S (beal_cone_up b) j t) x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_BOSE_LAWS_TO_QUERY_LAWS o
  MATCH_MP BEAL_BOSE_LAWS) THEN
  MP_TAC(ISPECL
 [`beal_lm_series (Lm:beal_lm)`; `W:(B,(B)beal_lm_iota)beal_pc_world`;
  `sj:beal_sector`; `si:beal_sector`;
  `(\i. beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) i))`;
  `beal_lm_query (Lm:beal_lm) sj S (beal_cone_up b) j t`; `x:beal_lm_value`]
 BEAL_PC_WORLD_HAS_RES) THEN
  ASM_SMT_TAC[BEAL_LM_SERIES; BEAL_LM_QUERY; BEAL_LM_QUERY_LAWS_RES_QUERY; BEAL_PC_WORLD_HAS_MONO;
    beal_lm_g_q; BEAL_LM_QUERY_LAWS_QUERY_MONO; BEAL_CONE_TEMP_UP]);;

let BEAL_LM_H_OUTPUT = prove
 (`!p (Lm:beal_lm) (D:beal_cut) S W s b u v t (j:real^2) c k x.
           beal_lm_local_model p Lm /\
           beal_prof_is_band s /\
           (!r. r IN beal_cone_sector_set (beal_cut_j D) ==> u <= beal_cone_temp r j) /\
           &0 < t /\
           beal_lm_g_score Lm c k /\
           (!r. r IN s ==> t - k <= r * (u - v)) /\
           beal_pc_world_has W (beal_lm_query Lm (beal_cut_i D) S (beal_cone_up b) j t) x
           ==> beal_pc_world_has W (beal_lm_layer Lm D S b (beal_prof_rise b v s))
                 (beal_lm_h_scale Lm S c x)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_BOSE_LAWS_TO_QUERY_LAWS o
  MATCH_MP BEAL_BOSE_LAWS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_SERIES) THEN
  SUBGOAL_THEN `&0 <= k` ASSUME_TAC THENL
 [ASM_MESON_TAC[BEAL_LM_G_SCORE_NONNEG]; ALL_TAC] THEN
  SUBGOAL_THEN `beal_prof_radial b (beal_prof_rise b v s)` ASSUME_TAC THENL
 [ASM_SMT_TAC[BEAL_PROF_WINDOW_TO_RADIAL; BEAL_PROF_IS_BAND_WINDOW_RISE];
  ALL_TAC] THEN
  REWRITE_TAC[beal_lm_h_scale] THEN
  MP_TAC(ISPECL
 [`beal_lm_series (Lm:beal_lm)`; `W:(B,(B)beal_lm_iota)beal_pc_world`;
  `beal_cut_i D`;
  `(\i. beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) i))`;
  `(\i. beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) i))`;
  `beal_lm_layer (Lm:beal_lm) D S b (beal_prof_rise b v s)`;
  `beal_cone_up b`; `beal_lm_g_sc (Lm:beal_lm) S c`; `x:beal_lm_value`]
 BEAL_PC_WORLD_HAS_PULL) THEN
  ANTS_TAC THENL
 [ASM_SMT_TAC[BEAL_LM_QUERY_GROUPS; BEAL_LM_LAYER; beal_lm_screen; BEAL_LM_G_SC];
  ALL_TAC] THEN
  DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  MATCH_MP_TAC BEAL_PC_WORLD_HAS_MONO THEN
  EXISTS_TAC `beal_lm_query (Lm:beal_lm) (beal_cut_i D) S (beal_cone_up b) j t` THEN
  ASM_SIMP_TAC[BEAL_LM_LAYER_PULL; REAL_LE_REFL; beal_lm_layer] THEN
  MP_TAC(ISPECL
 [`beal_lm_series (Lm:beal_lm)`; `beal_cut_i D`; `beal_cut_j D`;
  `(\i. beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) i))`;
  `beal_lm_raster (Lm:beal_lm) (beal_cut_j D) S b
     (beal_lm_g_bend b k (beal_prof_rise b v s))`;
  `beal_lm_query (Lm:beal_lm) (beal_cut_i D) S (beal_cone_up b) j t`;
  `beal_cone_up b`] BEAL_PC_PROBE_FOCUS_LE_IFF) THEN
  ANTS_TAC THENL
 [ASM_SMT_TAC[BEAL_CUT_LE; BEAL_LM_RASTER_SCREEN; BEAL_LM_QUERY; BEAL_LM_QUERY_LAWS_TAP_LE_QUERY];
  DISCH_THEN SUBST1_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL
 [`beal_cut_i D`; `beal_cut_j D`; `S:beal_shape`; `beal_cone_up b`;
  `j:real^2`; `t:real`] o MATCH_MP BEAL_LM_QUERY_LAWS_RES_QUERY) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE; BEAL_CUT_LE] THEN DISCH_THEN SUBST1_TAC THEN
  TRANS_TAC BEAL_PC_PROBE_LE_TRANS `beal_lm_query (Lm:beal_lm) (beal_cut_j D) S (beal_cone_up b)
    (beal_cone_up u) t` THEN
  CONJ_TAC THENL
 [ASM_SMT_TAC[BEAL_LM_RASTER_LINE; beal_lm_g_q; BEAL_LM_RASTER_MONO; BEAL_LM_G_RADIAL_BEND;
    BEAL_LM_G_RADIAL_LINE; beal_lm_g_bend; BEAL_LM_G_LINE; BEAL_PROF_RISE;
    REAL_LE_DIV; REAL_LE_LDIV_EQ];
  ASM_SIMP_TAC[BEAL_LM_QUERY_LAWS_QUERY_MONO; REAL_LE_REFL; REAL_LT_IMP_LE; BEAL_CONE_TEMP_UP]]);;

let BEAL_LM_H_BINARY_SCALE_BILIN = prove
 (`!S S' S'' be (r:(idx)ring) c d x y.
      beal_prof_shape_bilin S S' S'' be /\
      c IN ring_carrier r /\ d IN ring_carrier r /\
      x IN beal_prof_shape_x S r /\ y IN beal_prof_shape_x S' r
      ==> beal_prof_shape_xscale S'' r (ring_mul r c d)
            (beal_prof_shape_bilin_xf S S' S'' be r x y) =
          beal_prof_shape_bilin_xf S S' S'' be r
            (beal_prof_shape_xscale S r c x) (beal_prof_shape_xscale S' r d y)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o ISPECL [`r:(idx)ring`] o MATCH_MP BEAL_PROF_SHAPE_BILIN_XF) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "xf1") (CONJUNCTS_THEN2 (K ALL_TAC)
    (LABEL_TAC "xfv"))) THEN
  FIRST_ASSUM(MP_TAC o ISPECL [`r:(idx)ring`] o MATCH_MP BEAL_PROF_SHAPE_BILIN_F) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "f1" o CONJUNCT1) THEN
  SUBGOAL_THEN
   `!T' e z. e IN ring_carrier (r:(idx)ring) /\ z IN beal_prof_shape_x T' r
             ==> beal_prof_shape_xscale T' r e z IN beal_prof_shape_x T' r /\
                 beal_prof_shape_vec T' r (beal_prof_shape_xscale T' r e z) =
                 beal_prof_shape_scale T' r e (beal_prof_shape_vec T' r z)`
  (LABEL_TAC "xs") THENL
   [ASM_SMT_TAC[BEAL_PROF_SHAPE_XSCALE; GROUP_HOMOMORPHISM_IN_CARRIER; BEAL_PROF_SHAPE_XGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!T' z. z IN beal_prof_shape_x T' (r:(idx)ring)
           ==> beal_prof_shape_vec T' r z IN
               group_carrier (beal_prof_shape_group T' r)`
  (LABEL_TAC "vc") THENL
   [SIMP_TAC[BEAL_PROF_SHAPE_CODE_VEC]; ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_PROF_SHAPE_BILIN_XF_IN; BEAL_PROF_SHAPE_CODE_VEC; RING_MUL;
    BEAL_PROF_SHAPE_SCALE_MUL_APPLY;
    BEAL_PROF_SHAPE_BILIN_SCALE_L; BEAL_PROF_SHAPE_BILIN_SCALE_R]);;

(* One term of the localized product                                         *)
let BEAL_LM_H_TERM = prove
 (`!p (Lm:beal_lm) (D:beal_cut) si sj S S' S'' be W s t b u v z c d x y.
           beal_lm_local_model p Lm /\
           beal_prof_shape_bilin S S' S'' be /\
           beal_cone_sector_le si (beal_cut_i D) /\
           beal_cone_sector_le sj (beal_cut_i D) /\
           beal_prof_is_band s /\
           beal_lm_h_pair si sj (beal_cut_j D) z /\
           (!r. r IN s ==> beal_lm_h_pair_reaches z r t) /\
           beal_lm_g_score Lm c u /\
           beal_lm_g_score Lm d v /\
           &0 < beal_lm_h_demand_score (beal_lm_h_pair_left z) + u /\
           beal_pc_world_has W
           (beal_lm_g_q Lm si S b (beal_lm_h_demand_height (beal_lm_h_pair_left z))
            (beal_lm_h_demand_score (beal_lm_h_pair_left z) + u))
           x /\
           &0 < beal_lm_h_demand_score (beal_lm_h_pair_right z) + v /\
           beal_pc_world_has W
           (beal_lm_g_q Lm sj S' b (beal_lm_h_demand_height (beal_lm_h_pair_right z))
            (beal_lm_h_demand_score (beal_lm_h_pair_right z) + v))
           y
           ==> beal_pc_world_has W (beal_lm_layer Lm D S'' b (beal_prof_rise b t s))
                 (beal_lm_h_product Lm S S' S'' be (beal_lm_h_scale Lm S c x)
                  (beal_lm_h_scale Lm S' d y))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_BOSE_LAWS_TO_QUERY_LAWS o
    MATCH_MP BEAL_BOSE_LAWS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_SERIES) THEN
  FIRST_ASSUM(fun lm ->
    let q = MATCH_MP BEAL_LM_G_Q lm in
    EVERY_ASSUM(fun th -> try STRIP_ASSUME_TAC(MATCH_MP BEAL_LM_SCREEN_NORMAL
      (CONJ (PART_MATCH rand q (rand(rator(concl th)))) th))
      with Failure _ -> ALL_TAC)) THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`W:(B,(B)beal_lm_iota)beal_pc_world`; `beal_cut_i D`; `S:beal_shape`;
    `S':beal_shape`; `S'':beal_shape`; `beal_cone_up b`;
    `beal_lm_h_pair_site z`;
    `beal_lm_h_demand_score (beal_lm_h_pair_left z) + u`;
    `beal_lm_h_demand_score (beal_lm_h_pair_right z) + v`; `x:beal_lm_value`;
    `y:beal_lm_value`;
    `be:beal_shape_bilin`] o MATCH_MP BEAL_LM_QUERY_LAWS_HAS_QUERY_BILIN) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_LM_H_INPUT; BEAL_LM_H_PAIR_TEMP_LEFT;
      BEAL_LM_H_PAIR_TEMP_RIGHT];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `D:beal_cut`; `S'':beal_shape`;
    `W:(B,(B)beal_lm_iota)beal_pc_world`; `s:real->bool`; `b:real`;
    `beal_lm_h_pair_height z`; `t:real`;
    `(beal_lm_h_demand_score (beal_lm_h_pair_left z) + u) +
     (beal_lm_h_demand_score (beal_lm_h_pair_right z) + v)`;
    `beal_lm_h_pair_site z`;
    `ring_mul (beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm))) c d`; `u + v`;
    `\i (w:(B,(B)beal_lm_iota)beal_pc_samples).
        beal_prof_shape_bilin_xf S S' S'' be (beal_lm_r (Lm:beal_lm) i)
          (x i w) (y i w)`]
   BEAL_LM_H_OUTPUT) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_LM_H_PAIR_TEMP_LOWER; BEAL_LM_G_SCORE_MUL; beal_lm_h_pair_reaches];
    DISCH_TAC] THEN
  MATCH_MP_TAC BEAL_PC_WORLD_HAS_CONGR THEN
  MAP_EVERY EXISTS_TAC
   [`beal_lm_series (Lm:beal_lm)`; `beal_cut_i D`;
    `\i. beal_prof_shape_xgroup S'' (beal_lm_r (Lm:beal_lm) i)`;
    `beal_lm_h_scale (Lm:beal_lm) S''
       (ring_mul (beal_cone_pm_ring (beal_lm_pm Lm)) c d)
       (\i (w:(B,(B)beal_lm_iota)beal_pc_samples).
          beal_prof_shape_bilin_xf S S' S'' be (beal_lm_r Lm i)
            (x i w) (y i w))`] THEN
  ASM_REWRITE_TAC[BEAL_LM_SERIES_CLAUSES; BEAL_PROF_SHAPE_XGROUP] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_LM_LAYER; beal_lm_screen];
    ASM_SMT_TAC[BEAL_LM_H_PRODUCT_VAL; BEAL_LM_H_SCALE_VAL];
    MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `c:B`] BEAL_LM_EVENTUALLY_MEM_S) THEN
    MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `d:B`] BEAL_LM_EVENTUALLY_MEM_S) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[beal_lm_g_score]) THEN ASM_REWRITE_TAC[IMP_IMP;
      GSYM EVENTUALLY_AND] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
    X_GEN_TAC `i:(B)beal_lm_iota` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
    REWRITE_TAC[beal_lm_h_scale; beal_lm_h_product; FUN_EQ_THM] THEN
    X_GEN_TAC `w:(B,(B)beal_lm_iota)beal_pc_samples` THEN
    REWRITE_TAC[beal_lm_g_sc] THEN
    ASM_SMT_TAC[BEAL_LM_RED_MUL; BEAL_LM_H_BINARY_SCALE_BILIN; beal_pc_val; BEAL_LM_RED]]);;

let BEAL_LM_H_BINARY_PRODUCT_ADD = prove
 (`!(Lm:beal_lm) S S' S'' be.
     beal_prof_shape_bilin S S' S'' be
     ==> (!x1 x2 y.
            beal_pc_val (\i. beal_prof_shape_x S (beal_lm_r Lm i)) x1 /\
            beal_pc_val (\i. beal_prof_shape_x S (beal_lm_r Lm i)) x2 /\
            beal_pc_val (\i. beal_prof_shape_x S' (beal_lm_r Lm i)) y
            ==> beal_lm_h_product Lm S S' S'' be
                  (beal_pc_val_add (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) x1 x2) y =
                beal_pc_val_add (\i. beal_prof_shape_xgroup S'' (beal_lm_r Lm i))
                  (beal_lm_h_product Lm S S' S'' be x1 y)
                  (beal_lm_h_product Lm S S' S'' be x2 y)) /\
         (!x y1 y2.
            beal_pc_val (\i. beal_prof_shape_x S (beal_lm_r Lm i)) x /\
            beal_pc_val (\i. beal_prof_shape_x S' (beal_lm_r Lm i)) y1 /\
            beal_pc_val (\i. beal_prof_shape_x S' (beal_lm_r Lm i)) y2
            ==> beal_lm_h_product Lm S S' S'' be x
                  (beal_pc_val_add (\i. beal_prof_shape_xgroup S' (beal_lm_r Lm i)) y1 y2) =
                beal_pc_val_add (\i. beal_prof_shape_xgroup S'' (beal_lm_r Lm i))
                  (beal_lm_h_product Lm S S' S'' be x y1)
                  (beal_lm_h_product Lm S S' S'' be x y2))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_pc_val] THEN STRIP_TAC THEN
  REWRITE_TAC[beal_lm_h_product; beal_pc_val_add; FUN_EQ_THM] THEN
  ASM_SMT_TAC[BEAL_PROF_SHAPE_BILIN_XF; group_homomorphism; BEAL_PROF_SHAPE_XGROUP]);;

let BEAL_LM_H_LOCAL_TERM = prove
 (`!p (Lm:beal_lm) (D:beal_cut) si sj S S' S'' be W s t u v f g M x y.
           beal_lm_local_model p Lm /\
           beal_prof_shape_bilin S S' S'' be /\
           beal_cone_sector_le si (beal_cut_i D) /\
           beal_cone_sector_le sj (beal_cut_i D) /\
           beal_prof_radial u f /\
           beal_prof_radial v g /\
           beal_pc_world_has W (beal_lm_raster Lm si S u f) x /\
           beal_pc_world_has W (beal_lm_raster Lm sj S' v g) y /\
           beal_prof_is_band s /\
           FINITE M /\
           (!z. z IN M ==> beal_lm_h_pair si sj (beal_cut_j D) z) /\
           (!z r. z IN M /\ r IN s ==> beal_lm_h_pair_reaches z r t) /\
           (!r1 r2. &0 <= r1 /\ &0 <= r2 ==> ?z. z IN M /\ beal_lm_h_demand_eligible
            (beal_lm_h_pair_left z) f r1 /\ beal_lm_h_demand_eligible (beal_lm_h_pair_right z) g r2)
           ==> eventually
                 (\b. beal_pc_world_has W (beal_lm_layer Lm D S'' b (beal_prof_rise b t s))
                  (beal_lm_h_product Lm S S' S'' be x y))
                 at_neginfinity`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_SERIES) THEN
  FIRST_ASSUM(fun lm ->
    let l = MATCH_MP (REWRITE_RULE[IMP_CONJ] BEAL_LM_RASTER_NORMAL) lm in
    EVERY_ASSUM(fun th ->
      try STRIP_ASSUME_TAC(MATCH_MP l th) with Failure _ -> ALL_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `Lm:beal_lm` o
    MATCH_MP (ONCE_REWRITE_RULE[SWAP_FORALL_THM]
      (GEN_ALL(SPEC_ALL BEAL_LM_H_BINARY_PRODUCT_ADD)))) THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `M:beal_lm_h_pair->bool`; `u:real`; `f:real->real`;
    `beal_lm_h_pair_left`; `W:(B,(B)beal_lm_iota)beal_pc_world`;
    `si:beal_sector`; `S:beal_shape`] BEAL_LM_H_LOCALIZE) THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `M:beal_lm_h_pair->bool`; `v:real`; `g:real->real`;
    `beal_lm_h_pair_right`; `W:(B,(B)beal_lm_iota)beal_pc_world`;
    `sj:beal_sector`; `S':beal_shape`] BEAL_LM_H_LOCALIZE) THEN
  ASM_REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `b:real` THEN REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "h2") (LABEL_TAC "h1")) THEN
  SUBGOAL_THEN
   `beal_pc_probe (beal_lm_series (Lm:beal_lm)) (beal_cut_i D)
      (\i. beal_prof_shape_xgroup S'' (beal_lm_r Lm i))
      (beal_lm_layer Lm D S'' b (beal_prof_rise b t s))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_LM_LAYER; beal_lm_screen];
    ALL_TAC] THEN
  REMOVE_THEN "h1" (MP_TAC o SPEC
   `\x':beal_lm_value.
       beal_pc_world_has (W:(B,(B)beal_lm_iota)beal_pc_world)
         (beal_lm_layer (Lm:beal_lm) D S'' b (beal_prof_rise b t s))
         (beal_lm_h_product Lm S S' S'' be x' y)`) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[BEAL_PC_WORLD_HAS_ADD];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC
     [`r1:real`; `c:B`; `k:real`; `x1:beal_lm_value`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `beal_pc_val (\i. beal_prof_shape_x S (beal_lm_r (Lm:beal_lm) i))
        (\i (w:(B,(B)beal_lm_iota)beal_pc_samples).
            beal_lm_g_sc Lm S c i (x1 i w))`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[BEAL_LM_H_SCALE_VAL; beal_lm_h_scale];
      ALL_TAC] THEN
    REMOVE_THEN "h2" (MP_TAC o SPEC
     `\y':beal_lm_value.
         beal_pc_world_has (W:(B,(B)beal_lm_iota)beal_pc_world)
           (beal_lm_layer (Lm:beal_lm) D S'' b (beal_prof_rise b t s))
           (beal_lm_h_product Lm S S' S'' be
              (\i w. beal_lm_g_sc Lm S c i (x1 i w)) y')`) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [ASM_SMT_TAC[BEAL_PC_WORLD_HAS_ADD];
        ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC
       [`r2:real`; `d:B`; `l:real`; `y1:beal_lm_value`] THEN
      STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`r1:real`; `r2:real`]) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `z:beal_lm_h_pair` STRIP_ASSUME_TAC) THEN
      UNDISCH_TAC
       `beal_lm_h_ready (Lm:beal_lm) (M:beal_lm_h_pair->bool) W si S f
          beal_lm_h_pair_left b r1 k x1` THEN
      UNDISCH_TAC
       `beal_lm_h_ready (Lm:beal_lm) (M:beal_lm_h_pair->bool) W sj S' g
          beal_lm_h_pair_right b r2 l y1` THEN
      REWRITE_TAC[beal_lm_h_ready] THEN
      DISCH_THEN(MP_TAC o SPEC `z:beal_lm_h_pair`) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN
      DISCH_THEN(MP_TAC o SPEC `z:beal_lm_h_pair`) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN
      MATCH_MP_TAC(REWRITE_RULE[beal_lm_h_scale] BEAL_LM_H_TERM) THEN
      ASM_SMT_TAC[];
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The bilinear profile rule.                                                *)
(* ------------------------------------------------------------------------- *)

let BEAL_LM_H_TAP_LE = prove
 (`!p (Lm:beal_lm) si S a u f.
           beal_lm_local_model p Lm /\
           beal_prof_radial u f /\
           a <= u
           ==> beal_pc_probe_le
                 (beal_pc_probe_tap (beal_lm_series Lm) si
                  (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) (beal_cone_up a))
                 (beal_lm_raster Lm si S u f)`,
  REPEAT STRIP_TAC THEN TRANS_TAC BEAL_PC_PROBE_LE_TRANS `beal_pc_probe_tap (beal_lm_series
    (Lm:beal_lm)) si (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) (beal_cone_up u)` THEN
  ASM_SMT_TAC[BEAL_PC_PROBE_TAP_MONO; BEAL_LM_G_UP_LE; BEAL_LM_SERIES; BEAL_LM_QUERY_GROUPS;
    BEAL_LM_TAP_LE_RASTER]);;

(* a value of a member of the raster is at every floor below the floor of    *)
(* the member                                                                *)
let BEAL_LM_H_RASTER_AT = prove
 (`!p (Lm:beal_lm) W si S a u f x.
        beal_lm_local_model p Lm /\
        beal_prof_radial u f /\
        a <= u /\
        beal_pc_world_has W (beal_lm_raster Lm si S u f) x
        ==> beal_pc_world_at (beal_lm_series Lm) W (beal_cone_up a) x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_SERIES) THEN
  FIRST_ASSUM(fun lm -> FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP (MATCH_MP (REWRITE_RULE[IMP_CONJ] BEAL_LM_RASTER_NORMAL) lm))) THEN
  SUBGOAL_THEN
   `beal_pc_world_has (W:(B,(B)beal_lm_iota)beal_pc_world)
      (beal_pc_probe_tap (beal_lm_series (Lm:beal_lm)) si
         (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) (beal_cone_up a)) x`
  MP_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_WORLD_HAS_MONO; BEAL_LM_H_TAP_LE];
    ASM_SIMP_TAC[BEAL_PC_WORLD_HAS_TAP; BEAL_LM_QUERY_GROUPS;
      BEAL_PROF_SHAPE_XGROUP]]);;

let BEAL_LM_H_PRODUCT_LSC = prove
 (`!p (Lm:beal_lm) (D:beal_cut) si sj S S' S'' be W a u v f g h x y.
           beal_lm_local_model p Lm /\
           beal_prof_shape_bilin S S' S'' be /\
           beal_prof_radial u f /\
           beal_prof_radial v g /\
           beal_prof_radial a h /\
           a <= u /\
           a <= v /\
           beal_cone_sector_le si (beal_cut_i D) /\
           beal_cone_sector_le sj (beal_cut_i D) /\
           beal_prof_energy_le si sj (beal_cut_j D) f g h /\
           (!x y. y < f x ==> ?de. &0 < de /\ !x'. abs (x' - x) < de ==> y < f x') /\
           (!x y. y < g x ==> ?de. &0 < de /\ !x'. abs (x' - x) < de ==> y < g x') /\
           beal_pc_world_has W (beal_lm_raster Lm si S u f) x /\
           beal_pc_world_has W (beal_lm_raster Lm sj S' v g) y
           ==> beal_pc_world_has W (beal_lm_layer Lm D S'' a h)
                 (beal_lm_h_product Lm S S' S'' be x y)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_SERIES) THEN
  SUBGOAL_THEN
   `!T'. beal_pc_groups (\i. beal_prof_shape_xgroup T' (beal_lm_r (Lm:beal_lm) i))`
  ASSUME_TAC THENL
   [GEN_TAC THEN ASM_SIMP_TAC[BEAL_LM_QUERY_GROUPS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. beal_pc_probe (beal_lm_series (Lm:beal_lm)) (beal_cut_i D)
          (\i. beal_prof_shape_xgroup S'' (beal_lm_r Lm i))
          (beal_lm_layer Lm D S'' a j)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_LM_LAYER; beal_lm_screen];
    ALL_TAC] THEN
  (* the typing of x and y, and the taps *)
  FIRST_ASSUM(fun lm ->
    let l = MATCH_MP (REWRITE_RULE[IMP_CONJ] BEAL_LM_RASTER_NORMAL) lm in
    EVERY_ASSUM(fun th ->
      try STRIP_ASSUME_TAC(MATCH_MP l th) with Failure _ -> ALL_TAC)) THEN
  SUBGOAL_THEN
   `beal_pc_world_at (beal_lm_series (Lm:beal_lm))
      (W:(B,(B)beal_lm_iota)beal_pc_world) (beal_cone_up a)
      (x:beal_lm_value) /\
    beal_pc_world_at (beal_lm_series (Lm:beal_lm)) W (beal_cone_up a)
      (y:beal_lm_value)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[BEAL_LM_H_RASTER_AT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pc_val (\i. beal_prof_shape_x S'' (beal_lm_r (Lm:beal_lm) i))
      (beal_lm_h_product Lm S S' S'' be x y)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_LM_H_PRODUCT_VAL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pc_world_typed (beal_lm_series (Lm:beal_lm))
      (W:(B,(B)beal_lm_iota)beal_pc_world) (beal_cut_i D)
      (beal_lm_h_product Lm S S' S'' be x y) /\
    beal_pc_world_at (beal_lm_series Lm) W (beal_cone_up a)
      (beal_lm_h_product Lm S S' S'' be x y)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[beal_lm_h_product; BEAL_PC_WORLD_TYPED_MAP2; BEAL_PC_WORLD_TYPED_MONO;
      BEAL_PC_WORLD_AT_MAP2];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pc_world_has (W:(B,(B)beal_lm_iota)beal_pc_world)
      (beal_pc_probe_tap (beal_lm_series (Lm:beal_lm)) (beal_cut_i D)
         (\i. beal_prof_shape_xgroup S'' (beal_lm_r Lm i)) (beal_cone_up a))
      (beal_lm_h_product Lm S S' S'' be x y)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_PC_WORLD_HAS_TAP; BEAL_PROF_SHAPE_XGROUP];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PC_WORLD_HAS_OF_APPROX THEN
  MAP_EVERY EXISTS_TAC
   [`beal_lm_series (Lm:beal_lm)`; `beal_cut_i D`;
    `\i. beal_prof_shape_xgroup S'' (beal_lm_r (Lm:beal_lm) i)`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`beal_lm_mu_shape (Lm:beal_lm) (beal_cut_j D) S'' (&1)`; `a:real`;
    `h:real->real`;
    `\j:real->real.
        beal_pc_world_has (W:(B,(B)beal_lm_iota)beal_pc_world)
          (beal_lm_layer (Lm:beal_lm) D S'' a j)
          (beal_lm_h_product Lm S S' S'' be x y)`;
    `e:real`] BEAL_LM_G_APPROX_OF_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[BEAL_LM_G_SPECTRUM_MU_SHAPE];
      ASM_SMT_TAC[BEAL_LM_LAYER_CONST];
      MAP_EVERY X_GEN_TAC [`g1:real->real`; `g2:real->real`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[GSYM BEAL_LM_LAYER_SUP; BEAL_PC_WORLD_HAS_SUP];
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      MP_TAC(ISPECL
       [`si:beal_sector`; `sj:beal_sector`; `beal_cut_j D`; `f:real->real`;
        `g:real->real`; `h:real->real`; `u:real`; `v:real`; `r:real`; `t:real`]
       BEAL_LM_H_FINITE_MENU) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `s:real->bool`
       (X_CHOOSE_THEN `M:beal_lm_h_pair->bool` STRIP_ASSUME_TAC)) THEN
      MP_TAC(SPEC_ALL BEAL_LM_H_LOCAL_TERM) THEN
      ASM_REWRITE_TAC[EVENTUALLY_AT_NEGINFINITY] THEN
      DISCH_THEN(X_CHOOSE_THEN `b0:real` (MP_TAC o SPEC `min b0 a`)) THEN
      REWRITE_TAC[REAL_ARITH `min b0 a <= b0`] THEN
      ABBREV_TAC `b = min b0 a` THEN DISCH_TAC THEN
      SUBGOAL_THEN `b <= a` ASSUME_TAC THENL
       [EXPAND_TAC "b" THEN REAL_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `beal_prof_radial b (beal_prof_rise b t s)` ASSUME_TAC THENL
       [ASM_SMT_TAC[BEAL_PROF_WINDOW_TO_RADIAL; BEAL_PROF_IS_BAND_WINDOW_RISE];
        ALL_TAC] THEN
      EXISTS_TAC `\r:real. max a (beal_prof_rise b t s r)` THEN
      REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[BEAL_PROF_RADIAL_RAISE; ETA_AX];
        MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `D:beal_cut`; `S'':beal_shape`;
                       `b:real`; `a:real`; `beal_prof_rise b t s`]
              BEAL_LM_LAYER_RAISE) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        ASM_REWRITE_TAC[BEAL_PC_WORLD_HAS_SUP];
        EXISTS_TAC `de:real` THEN ASM_SMT_TAC[BEAL_PROF_RISE_OF_MEM]]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:real->real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `beal_lm_layer (Lm:beal_lm) D S'' a j` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `D:beal_cut`; `S'':beal_shape`;
                 `a:real`; `h:real->real`; `j:real->real`]
        BEAL_LM_LAYER_DEFECT) THEN
  ASM_REWRITE_TAC[BEAL_LM_SERIES_CLAUSES] THEN DISCH_TAC THEN
  BEAL_LM_G_COMPLETE_ASYM_TAC);;

let BEAL_LM_H_BINARY_SEES_VAL = prove
 (`!(L:beal_series) (A:I->beal_env) R W x.
        beal_pc_read L A R /\ beal_pc_world_sees W R x
        ==> beal_pc_val (\i. beal_cone_env_carrier (A i)) x`,
  REWRITE_TAC[beal_pc_world_sees] THEN MESON_TAC[BEAL_PC_READ_NORMAL]);;

(* The bilinear profile rule for measurable inputs                           *)
let BEAL_LM_H_READ_PRODUCT_LE = prove
 (`!p (Lm:beal_lm) (D:beal_cut) si sj S S' S'' be a u v f g h A x y.
           beal_lm_local_model p Lm /\
           beal_prof_shape_bilin S S' S'' be /\
           beal_prof_radial u f /\
           beal_prof_radial v g /\
           beal_prof_radial a h /\
           a <= u /\
           a <= v /\
           beal_cone_sector_le si (beal_cut_i D) /\
           beal_cone_sector_le sj (beal_cut_i D) /\
           beal_prof_energy_le si sj (beal_cut_j D) f g h /\
           beal_pc_envs A /\
           (!i w. w IN beal_cone_env_carrier (A i) ==> x i w IN beal_prof_shape_x S (beal_lm_r Lm i)) /\
           (!i w. w IN beal_cone_env_carrier (A i) ==> y i w IN beal_prof_shape_x S'
            (beal_lm_r Lm i)) /\
           eventually (\i. beal_cone_env_typed (A i) si (x i)) beal_lm_u /\
           eventually (\i. beal_cone_env_typed (A i) sj (y i)) beal_lm_u /\
           eventually
           (\i. beal_cone_env_typed (A i) (beal_cut_i D)
            (\w. beal_prof_shape_bilin_xf S S' S'' be (beal_lm_r Lm i) (x i w) (y i w)))
           beal_lm_u
           ==> beal_pc_read_le
                 (beal_pc_probe_read (beal_lm_series Lm) (beal_cut_i D)
                  (\i. beal_prof_shape_xgroup S'' (beal_lm_r Lm i)) A (beal_lm_layer Lm D S'' a h)
                  (\i w. beal_prof_shape_bilin_xf S S' S'' be (beal_lm_r Lm i) (x i w) (y i w)))
                 (beal_pc_read_sup
                  (beal_pc_probe_read (beal_lm_series Lm) si
                   (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) A (beal_lm_raster Lm si S u f) x)
                  (beal_pc_probe_read (beal_lm_series Lm) sj
                   (\i. beal_prof_shape_xgroup S' (beal_lm_r Lm i)) A (beal_lm_raster Lm sj S' v g)
                   y))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_SERIES) THEN
  SUBGOAL_THEN
   `!T' sk a' g'. beal_pc_probe (beal_lm_series (Lm:beal_lm)) sk
              (\i. beal_prof_shape_xgroup T' (beal_lm_r Lm i))
              (beal_lm_raster Lm sk T' a' g')`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN ASM_SIMP_TAC[BEAL_LM_RASTER_SCREEN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pc_probe (beal_lm_series (Lm:beal_lm)) (beal_cut_i D)
      (\i. beal_prof_shape_xgroup S'' (beal_lm_r Lm i))
      (beal_lm_layer Lm D S'' a h)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_LM_LAYER; beal_lm_screen];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i w. w IN beal_cone_env_carrier ((A:(B)beal_lm_iota->beal_env) i)
          ==> beal_prof_shape_bilin_xf S S' S'' be (beal_lm_r (Lm:beal_lm) i)
                (x i w) (y i w) IN beal_prof_shape_x S'' (beal_lm_r Lm i)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PROF_SHAPE_BILIN_XF; GROUP_HOMOMORPHISM_IN_CARRIER; BEAL_PROF_SHAPE_XGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!f0. beal_pc_read (beal_lm_series (Lm:beal_lm)) A
            (beal_pc_probe_read (beal_lm_series Lm) si
               (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) A
               (beal_lm_raster Lm si S u f0) x)) /\
    (!g0. beal_pc_read (beal_lm_series (Lm:beal_lm)) A
            (beal_pc_probe_read (beal_lm_series Lm) sj
               (\i. beal_prof_shape_xgroup S' (beal_lm_r Lm i)) A
               (beal_lm_raster Lm sj S' v g0) y)) /\
    beal_pc_read (beal_lm_series (Lm:beal_lm)) A
      (beal_pc_probe_read (beal_lm_series Lm) (beal_cut_i D)
         (\i. beal_prof_shape_xgroup S'' (beal_lm_r Lm i)) A
         (beal_lm_layer Lm D S'' a h)
         (\i w. beal_prof_shape_bilin_xf S S' S'' be (beal_lm_r Lm i)
                  (x i w) (y i w)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_PROBE_READ; BEAL_PROF_SHAPE_XGROUP];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_PC_READ_SUP; ISPECL
   [`beal_lm_series (Lm:beal_lm)`; `A:(B)beal_lm_iota->beal_env`]
   BEAL_PC_READ_LE_IFF_UB_ZERO] THEN
  MATCH_MP_TAC BEAL_PC_READ_UB_OF_APPROX THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN REWRITE_TAC[REAL_ADD_LID] THEN
  MP_TAC(ISPECL [`beal_lm_mu_shape (Lm:beal_lm) si S (&1)`; `u:real`;
                 `f:real->real`; `e / &2`] BEAL_LM_G_EXISTS_LSC) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_HALF; BEAL_LM_G_SPECTRUM_MU_SHAPE];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f':real->real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`beal_lm_mu_shape (Lm:beal_lm) sj S' (&1)`; `v:real`;
                 `g:real->real`; `e / &2`] BEAL_LM_G_EXISTS_LSC) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_HALF; BEAL_LM_G_SPECTRUM_MU_SHAPE];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g':real->real` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC BEAL_PC_READ_UB_WEAKEN THEN
  EXISTS_TAC
   `\i. beal_pc_probe_defect (beal_lm_series (Lm:beal_lm)) si
          (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
          (beal_lm_raster Lm si S u f') (beal_lm_raster Lm si S u f) i +
        beal_pc_probe_defect (beal_lm_series Lm) sj
          (\i. beal_prof_shape_xgroup S' (beal_lm_r Lm i))
          (beal_lm_raster Lm sj S' v g') (beal_lm_raster Lm sj S' v g) i` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_PC_READ_UB_MONO THEN
    MAP_EVERY EXISTS_TAC
     [`beal_pc_read_sup
         (beal_pc_probe_read (beal_lm_series (Lm:beal_lm)) si
            (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) A
            (beal_lm_raster Lm si S u f') x)
         (beal_pc_probe_read (beal_lm_series Lm) sj
            (\i. beal_prof_shape_xgroup S' (beal_lm_r Lm i)) A
            (beal_lm_raster Lm sj S' v g') y)`;
      `beal_pc_read_sup
         (beal_pc_probe_read (beal_lm_series (Lm:beal_lm)) si
            (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) A
            (beal_lm_raster Lm si S u f) x)
         (beal_pc_probe_read (beal_lm_series Lm) sj
            (\i. beal_prof_shape_xgroup S' (beal_lm_r Lm i)) A
            (beal_lm_raster Lm sj S' v g) y)`] THEN
    ASM_SIMP_TAC[BEAL_PC_READ_SUP; BEAL_PC_READ_LE_REFL] THEN CONJ_TAC THENL
     [MATCH_MP_TAC BEAL_PC_READ_UB_SUP THEN ASM_REWRITE_TAC[ETA_AX] THEN
      ASM_SMT_TAC[BEAL_PC_PROBE_READ_UB; BEAL_PROF_SHAPE_XGROUP; BEAL_LM_SERIES_CLAUSES];
      ALL_TAC] THEN
    REWRITE_TAC[BEAL_PC_READ_LE_IFF; BEAL_PC_WORLD_SEES_SUP] THEN
    MAP_EVERY X_GEN_TAC
     [`W:(B,(B)beal_lm_iota)beal_pc_world`; `x0:beal_lm_value`] THEN
    DISCH_THEN(fun th -> MP_TAC th THEN
     SUBGOAL_THEN
      `beal_pc_val (\i. beal_cone_env_carrier ((A:(B)beal_lm_iota->beal_env) i))
         (x0:beal_lm_value)` ASSUME_TAC THENL
      [MP_TAC(CONJUNCT1 th) THEN ASM_MESON_TAC[BEAL_LM_H_BINARY_SEES_VAL];
       ALL_TAC]) THEN
    ASM_SIMP_TAC[BEAL_PC_WORLD_SEES_READ; BEAL_PROF_SHAPE_XGROUP;
      BEAL_LM_SERIES_CLAUSES] THEN
    STRIP_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[BEAL_LM_H_PRODUCT] BEAL_LM_H_PRODUCT_LSC) THEN
    MAP_EVERY EXISTS_TAC
     [`p:num`; `si:beal_sector`; `sj:beal_sector`; `u:real`; `v:real`;
      `f':real->real`; `g':real->real`] THEN
    ASM_SMT_TAC[BEAL_PROF_ENERGY_LE_MONO];
    MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `S:beal_shape`;
                   `u:real`; `f':real->real`; `f:real->real`]
          BEAL_LM_RASTER_DEFECT) THEN
    MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `sj:beal_sector`; `S':beal_shape`;
                   `v:real`; `g':real->real`; `g:real->real`]
          BEAL_LM_RASTER_DEFECT) THEN
    ASM_REWRITE_TAC[BEAL_LM_SERIES_CLAUSES] THEN REPEAT DISCH_TAC THEN
    BEAL_LM_G_COMPLETE_ASYM_TAC]);;

type_invention_error := false;;
