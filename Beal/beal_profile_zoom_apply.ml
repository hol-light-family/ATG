(* ========================================================================= *)
(* The rules of the local models applied in the zoomed world of a scaled     *)
(* model. The readings of a win and of a view are packs of readings of       *)
(* frames and layers; hence the interpolation rule of views, the profile     *)
(* product rule (a bilinear operation on two window values has the view of   *)
(* every profile that the energy inequality allows) and the Frobenius rule   *)
(* (the q-th power of a value in the window of the profile dilated by q is   *)
(* in the window of the profile, for profiles that are low for kappa times   *)
(* the logarithm of the residue prime): three of the eighteen rules of the   *)
(* window laws of Beal/beal_profile_rules.ml. To transport a rule from       *)
(* values of the inputs to a value of the output, a reading inequality is    *)
(* packed, and the rule is inferred in the zoomed world by assigning letters *)
(* with the sector types of the inputs, after a shift that makes the floors  *)
(* nonnegative.                                                              *)
(*                                                                           *)
(* The theorems (the file has no definition):                                *)
(*   BEAL_SM_ZOOMING_READ_WIN, _READ_VIEW   the readings of a win and of a   *)
(*                                          view are packs of readings       *)
(*   BEAL_SM_ZOOMING_INTERP_VIEW            the interpolation rule of views  *)
(*   BEAL_SM_ZOOMING_ASSIGN                 the letters of a window value    *)
(*   BEAL_SM_ZOOMING_READ_BILIN, _HAS_BILIN, _HAS_VIEW_BILIN_MIXED           *)
(*                                          the profile product rule         *)
(*   BEAL_SM_ZOOMING_LOW_PHYS, _READ_FROB, _POW_POS_REAL, _HAS_FROB,         *)
(*   _HAS_WIN_FROB                          the Frobenius rule               *)
(*                                                                           *)
(* Encoding (as Beal/beal_profile_zoom_basic.ml; the rules as in             *)
(* Beal/beal_profile_rules.ml).                                              *)
(* - The environments are A:beal_sm_iota->beal_env with beal_pc_envs A; a    *)
(*   map of readings is x:beal_sm_iota->idx->idx typed at EVERY total index  *)
(*   on the carriers; that x is eventually typed at the sector si is         *)
(*   eventually (\z. beal_cone_env_typed (A z) si (x z)) (beal_sm_uu Z); an  *)
(*   element of a carrier is c.                                              *)
(* - The pack of the readings R i along the zoom ultrafilter is              *)
(*   beal_pc_read_pack (beal_sm_u Z) beal_lm_u                               *)
(*   (\i j. beal_lm_pm (beal_sm_lab Z i)) (\i j. A (i,j)) R: the curried     *)
(*   family of environments of the pack is (\i j. A (i,j)), the member at i  *)
(*   reads along (\j. x (i,j)) on the environments (\j. A (i,j)); the pack   *)
(*   laws give the reading on (\z. A (FST z,SND z)), which is A (PAIR,       *)
(*   ETA_AX).                                                                *)
(* - The cut is D:beal_cut (the rules of beal_sm_window_laws call it c); the *)
(*   shapes are S, S', S''; the floors are u, v' and a; the bilinear map is  *)
(*   be, its map on the carriers is                                          *)
(*   beal_prof_shape_bilin_xf S S' S'' be (beal_sm_r Z z); the energy        *)
(*   inequality is beal_prof_energy_le si sj (beal_cut_j D) f g h.           *)
(* - A world W and a value x are typed by a hypothesis                       *)
(*   beal_pc_world_has W .. x (probes are normalized); that x is assigned to *)
(*   the environments A is beal_pc_world_assigns (beal_sm_series Z) W A x;   *)
(*   the atoms of BEAL_SM_ZOOMING_ASSIGN are                                 *)
(*   (\z. beal_cone_env_atom si (beal_prof_shape_x S (beal_sm_r Z z))).      *)
(* - Frobenius: the shape is Beal_shape_id and the family of groups is       *)
(*   (\z. ring_additive_group (beal_sm_r Z z)) (the form of the statements   *)
(*   about Beal_shape_id: Beal/beal_profile_definitions.ml); the q-th power  *)
(*   is ring_pow (beal_sm_r Z z) (x z w) q with q a natural number; the      *)
(*   scaled argument is &q * r; the residue prime is                         *)
(*   tr_arith_fin_place_res_prime k v, and its logarithm is log (the term of *)
(*   the Frobenius rule of beal_sm_window_laws and of BEAL_SM_VAL_P). In     *)
(*   BEAL_SM_ZOOMING_LOW_PHYS the right side is --(log (av p)) with av p =   *)
(*   beal_cone_pm_av (beal_lm_pm (beal_sm_lab Z i)) (ring_of_num             *)
(*   (beal_cone_pm_ring (beal_lm_pm (beal_sm_lab Z i))) p), the term of the  *)
(*   hypothesis beal_lm_h_low of BEAL_LM_H_HAS_RASTER_FROB (the absolute     *)
(*   value of the residue prime is positive in a local model:                *)
(*   BEAL_LM_AV_P_POS).                                                      *)
(* - BEAL_SM_ZOOMING_INTERP_VIEW, _HAS_VIEW_BILIN_MIXED, _HAS_WIN_FROB have  *)
(*   the TEXT of the rules of beal_sm_window_laws under the hypothesis       *)
(*   beal_sm_scaled_model k v kappa Z, except that                           *)
(*   BEAL_SM_ZOOMING_INTERP_VIEW has NO hypothesis 0 <= t <= 1.              *)
(* - BEAL_SM_ZOOMING_READ_WIN, _READ_VIEW, _READ_BILIN, _READ_FROB have the  *)
(*   hypotheses beal_pc_envs A and the typing of the maps at every index.    *)
(* - BEAL_SM_ZOOMING_LOW_PHYS is stated unfolded (it is                      *)
(*   beal_lm_h_low a (--log ..) (beal_sm_zooming_phys Z i f) by              *)
(*   REWRITE_TAC[beal_lm_h_low]).                                            *)
(* The Bose laws: the statements have the typing only, and the file has the  *)
(* needs line of Beal/beal_bose_existence.ml. No proof of this file cites a  *)
(* Bose law itself; the laws enter through BEAL_LM_INTERP_LAYER,             *)
(* BEAL_LM_H_READ_PRODUCT_LE, BEAL_LM_H_HAS_RASTER_FROB and the statements   *)
(* of Beal/beal_profile_zoom_basic.ml.                                       *)
(* Lemma: BEAL_SM_ZOOMING_PROD_ATOM_TYPED (the projections of a product of   *)
(* two atoms are typed at the sectors of the atoms, and a function of both   *)
(* letters is typed at every sector above both; for                          *)
(* BEAL_SM_ZOOMING_HAS_BILIN).                                               *)
(* Inputs: Beal/beal_profile_zoom_scale.ml (BEAL_SM_ZOOMING_PHYS_DILATE; and *)
(* through it Beal/beal_profile_zoom_basic.ml: beal_sm_zooming_frame,        *)
(* beal_sm_zooming_phys, the pack forms, BEAL_SM_ZOOMING_LAB_READ,           *)
(* _HAS_WIN_SHIFT, _HAS_VIEW_UNSHIFT, _TAP_LE_WIN),                          *)
(* Beal/beal_profile_raster_interpolation.ml                                 *)
(* (BEAL_LM_INTERP_LAYER), Beal/beal_profile_product_binary.ml               *)
(* (BEAL_LM_H_READ_PRODUCT_LE), Beal/beal_profile_product_frobenius.ml       *)
(* (BEAL_LM_H_HAS_RASTER_FROB, beal_lm_h_low),                               *)
(* Tensor/tr_arith_place_value.ml of the prelude                             *)
(* (TR_ARITH_FIN_PLACE_ABV_RES_PRIME, for BEAL_SM_ZOOMING_LOW_PHYS). Uses    *)
(* the Bose laws. Proofs. BEAL_SM_ZOOMING_READ_WIN, _READ_VIEW:              *)
(* BEAL_PC_READ_PACK_READ with BEAL_SM_EVENTUALLY_IFF.                       *)
(* BEAL_SM_ZOOMING_INTERP_VIEW: BEAL_SM_ZOOMING_READ_VIEW,                   *)
(* BEAL_PC_READ_INTERP_PACK and BEAL_LM_INTERP_LAYER at every laboratory.    *)
(* BEAL_SM_ZOOMING_ASSIGN: BEAL_PC_WORLD_ASSIGNS_ATOM,                       *)
(* BEAL_PC_WORLD_HAS_TAP, BEAL_PC_PROBE_TAP_MONO,                            *)
(* BEAL_SM_ZOOMING_TAP_LE_WIN. BEAL_SM_ZOOMING_READ_BILIN:                   *)
(* BEAL_SM_ZOOMING_READ_VIEW, _READ_WIN, BEAL_PC_READ_PACK_SUP,              *)
(* BEAL_PC_READ_PACK_MONO and BEAL_LM_H_READ_PRODUCT_LE with                 *)
(* BEAL_PROF_ENERGY_LE_DILATE. BEAL_SM_ZOOMING_HAS_VIEW_BILIN_MIXED from     *)
(* BEAL_SM_ZOOMING_HAS_BILIN and BEAL_SM_ZOOMING_HAS_WIN_FROB from           *)
(* BEAL_SM_ZOOMING_HAS_FROB (the shift by beal_cone_up (--a):                *)
(* BEAL_SM_ZOOMING_HAS_WIN_SHIFT, _HAS_VIEW_UNSHIFT,                         *)
(* BEAL_PROF_ENERGY_LE_ADD). The typing of the readings at a laboratory is   *)
(* BEAL_SM_ZOOMING_LAB_READ, that of a window value BEAL_SM_WIN_NORMAL.      *)
(* BEAL_SM_ZOOMING_LOW_PHYS: BEAL_SM_AV_EMB,                                 *)
(* TR_ARITH_FIN_PLACE_ABV_RES_PRIME, LOG_RPOW, BEAL_SM_BT_EQ.                *)
(* Bookkeeping with the laws of readings, no analysis:                       *)
(* - BEAL_SM_ZOOMING_HAS_BILIN: the environments A z = beal_cone_env_prod    *)
(*   (atom si (carrier of S)) (atom sj (carrier of S')), the maps            *)
(*   (\z. ixfst), (\z. ixsnd) and (\z c. bilin (ixfst c) (ixsnd c)), the     *)
(*   value (\z w. ixpair (x z w) (y z w)); BEAL_PC_WORLD_ASSIGNS_PROD with   *)
(*   BEAL_SM_ZOOMING_ASSIGN twice; BEAL_SM_ZOOMING_READ_BILIN with           *)
(*   BEAL_PC_READ_LE_IFF, BEAL_PC_WORLD_SEES_SUP, BEAL_PC_WORLD_SEES_READ    *)
(*   three times.                                                            *)
(* - BEAL_SM_ZOOMING_READ_FROB: BEAL_SM_ZOOMING_READ_WIN at Beal_shape_id    *)
(*   (BEAL_PROF_SHAPE_ID_X) for x and for its q-th power,                    *)
(*   BEAL_PC_READ_PACK_MONO; at a laboratory BEAL_PC_READ_LE_IFF,            *)
(*   BEAL_PC_WORLD_SEES_READ twice, BEAL_SM_ZOOMING_PHYS_DILATE and          *)
(*   BEAL_LM_H_HAS_RASTER_FROB with BEAL_SM_ZOOMING_LOW_PHYS                 *)
(*   (REWRITE_TAC[beal_lm_h_low]). The laboratory is not abbreviated (the    *)
(*   typing facts are quantified over the index).                            *)
(* - BEAL_SM_ZOOMING_HAS_FROB: BEAL_SM_ZOOMING_READ_FROB at the atoms        *)
(*   (\z. beal_cone_env_atom si (ring_carrier (beal_sm_r Z z))) and the      *)
(*   identity maps (BEAL_CONE_ENV_TYPED_ATOM), BEAL_PC_WORLD_SEES_READ       *)
(*   twice, BEAL_SM_ZOOMING_ASSIGN at the dilated profile                    *)
(*   (BEAL_PROF_RADIAL_DILATE, BEAL_SM_ZOOMING_POW_POS_REAL).                *)
(* Arithmetic priority: real. The natural number variables q, n are          *)
(* annotated.                                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_profile_zoom_scale.ml";;
needs "Beal/beal_profile_raster_interpolation.ml";;
needs "Beal/beal_profile_product_binary.ml";;
needs "Beal/beal_profile_product_frobenius.ml";;
needs "Beal/beal_bose_existence.ml";;        (* the Bose laws *)
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The readings of a win and of a view are packs of readings.                *)
(* ------------------------------------------------------------------------- *)

let BEAL_SM_ZOOMING_READ_WIN = prove
 (`!(k:K ring) v kappa (Z:beal_sm) si S a f A x.
        beal_sm_scaled_model k v kappa Z /\
        beal_pc_envs A /\
        (!z c. c IN beal_cone_env_carrier (A z)
               ==> x z c IN beal_prof_shape_x S (beal_sm_r Z z)) /\
        eventually (\z. beal_cone_env_typed (A z) si (x z)) (beal_sm_uu Z)
        ==> beal_pc_probe_read (beal_sm_series Z) si
              (\z. beal_prof_shape_xgroup S (beal_sm_r Z z)) A
              (beal_sm_win Z si S a f) x =
            beal_pc_read_pack (beal_sm_u Z) beal_lm_u
              (\i j. beal_lm_pm (beal_sm_lab Z i)) (\i j. A (i,j))
              (\i. beal_pc_probe_read (beal_lm_series (beal_sm_lab Z i)) si
                     (\j. beal_prof_shape_xgroup S
                            (beal_lm_r (beal_sm_lab Z i) j))
                     (\j. A (i,j))
                     (beal_sm_zooming_frame Z i si S a f) (\j. x (i,j)))`,
  ASM_SIMP_TAC[BEAL_SM_ZOOMING_PACK_TYPING; beal_pc_envs; beal_sm_r; FORALL_PAIR_THM;
    BEAL_SM_EVENTUALLY_IFF; BEAL_SM_ZOOMING_WIN; BEAL_SM_SERIES_PACK; beal_lm_series;
    BEAL_PC_READ_PACK_READ; BEAL_PROF_SHAPE_XGROUP; ETA_AX]);;

let BEAL_SM_ZOOMING_READ_VIEW = prove
 (`!(k:K ring) v kappa (Z:beal_sm) (D:beal_cut) S a f A x.
        beal_sm_scaled_model k v kappa Z /\
        beal_pc_envs A /\
        (!z c. c IN beal_cone_env_carrier (A z)
               ==> x z c IN beal_prof_shape_x S (beal_sm_r Z z)) /\
        eventually (\z. beal_cone_env_typed (A z) (beal_cut_i D) (x z))
                   (beal_sm_uu Z)
        ==> beal_pc_probe_read (beal_sm_series Z) (beal_cut_i D)
              (\z. beal_prof_shape_xgroup S (beal_sm_r Z z)) A
              (beal_sm_view Z D S a f) x =
            beal_pc_read_pack (beal_sm_u Z) beal_lm_u
              (\i j. beal_lm_pm (beal_sm_lab Z i)) (\i j. A (i,j))
              (\i. beal_pc_probe_read (beal_lm_series (beal_sm_lab Z i))
                     (beal_cut_i D)
                     (\j. beal_prof_shape_xgroup S
                            (beal_lm_r (beal_sm_lab Z i) j))
                     (\j. A (i,j))
                     (beal_lm_layer (beal_sm_lab Z i) D S a
                        (beal_sm_zooming_phys Z i f))
                     (\j. x (i,j)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_SM_ZOOMING_PACK_TYPING) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[beal_lm_screen; beal_lm_series] o
    MATCH_MP BEAL_LM_LAYER o SPEC_ALL o MATCH_MP BEAL_SM_LAB) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP BEAL_SM_ZOOMING_VIEW th]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [beal_pc_envs; beal_sm_r; FORALL_PAIR_THM; BEAL_SM_EVENTUALLY_IFF]) THEN
  ASM_SIMP_TAC[BEAL_SM_SERIES_PACK; beal_lm_series;
    BEAL_PC_READ_PACK_READ; beal_pc_envs; BEAL_PROF_SHAPE_XGROUP; ETA_AX;
    beal_sm_r]);;

(* ------------------------------------------------------------------------- *)
(* Interpolation (with the Bose laws): one of the rules of the window laws.  *)
(* ------------------------------------------------------------------------- *)

let BEAL_SM_ZOOMING_INTERP_VIEW = prove
 (`!(k:K ring) v kappa (Z:beal_sm) (D:beal_cut) S a b m f g h t A x.
        beal_sm_scaled_model k v kappa Z /\
        beal_prof_radial a f /\
        beal_prof_radial b g /\
        beal_prof_radial m h /\
        (!r. &0 < r ==> h r <= (&1 - t) * f r + t * g r) /\
        beal_pc_envs A /\
        (!z c. c IN beal_cone_env_carrier (A z)
               ==> x z c IN beal_prof_shape_x S (beal_sm_r Z z)) /\
        eventually (\z. beal_cone_env_typed (A z) (beal_cut_i D) (x z))
                   (beal_sm_uu Z)
        ==> beal_pc_read_interp (beal_sm_series Z) A t
              (beal_pc_probe_read (beal_sm_series Z) (beal_cut_i D)
                 (\z. beal_prof_shape_xgroup S (beal_sm_r Z z)) A
                 (beal_sm_view Z D S a f) x)
              (beal_pc_probe_read (beal_sm_series Z) (beal_cut_i D)
                 (\z. beal_prof_shape_xgroup S (beal_sm_r Z z)) A
                 (beal_sm_view Z D S b g) x)
              (beal_pc_probe_read (beal_sm_series Z) (beal_cut_i D)
                 (\z. beal_prof_shape_xgroup S (beal_sm_r Z z)) A
                 (beal_sm_view Z D S m h) x)`,
  let uu = `beal_sm_uu (Z:beal_sm)` in
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_SM_ZOOMING_PACK_TYPING) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_LAB) THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC
     [MATCH_MP (REWRITE_RULE[IMP_CONJ] BEAL_SM_ZOOMING_READ_VIEW) th] THEN
    MATCH_MP_TAC(REWRITE_RULE[ETA_AX; GSYM BEAL_SM_SERIES_PACK] (ISPECL
     [`beal_sm_u (Z:beal_sm)`; `beal_lm_u:((B)beal_lm_iota)net`;
      `\(i:I) (j:(B)beal_lm_iota). beal_lm_pm (beal_sm_lab (Z:beal_sm) i)`;
      `\(i:I) (j:(B)beal_lm_iota). (A:beal_sm_iota->beal_env) (i,j)`]
     BEAL_PC_READ_INTERP_PACK)) THEN
    ASM_SIMP_TAC
     [MATCH_MP (REWRITE_RULE[IMP_CONJ] BEAL_SM_ZOOMING_LAB_READ) th]) THEN
  FIRST_X_ASSUM(MP_TAC o check (free_in uu o concl)) THEN
  REWRITE_TAC[BEAL_SM_EVENTUALLY_IFF] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `i:I` THEN REWRITE_TAC[GSYM beal_lm_series] THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_LM_INTERP_LAYER THEN
  ASM_SMT_TAC[beal_sm_r; beal_pc_envs; BEAL_SM_ZOOMING_RADIAL; beal_sm_zooming_phys;
    REAL_LT_MUL; BEAL_SM_B_POS]);;

(* ------------------------------------------------------------------------- *)
(* The transport of a rule from the stages to the zoomed world: the letters  *)
(* of a window value.                                                        *)
(* ------------------------------------------------------------------------- *)

(* A value in a window of nonnegative floor is assigned to the atoms of the  *)
(* sector of the window                                                      *)
let BEAL_SM_ZOOMING_ASSIGN = prove
 (`!(k:K ring) v kappa (Z:beal_sm) W si S a f x.
        beal_sm_scaled_model k v kappa Z /\
        beal_prof_radial a f /\
        &0 <= a /\
        beal_pc_world_has W (beal_sm_win Z si S a f) x
        ==> beal_pc_world_assigns (beal_sm_series Z) W
              (\z. beal_cone_env_atom si (beal_prof_shape_x S (beal_sm_r Z z)))
              x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `S:beal_shape` o
    MATCH_MP BEAL_SM_SHAPE_GROUPS) THEN
  FIRST_ASSUM(fun sm -> FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP (MATCH_MP (REWRITE_RULE[IMP_CONJ] BEAL_SM_WIN_NORMAL) sm))) THEN
  ASM_SIMP_TAC[BEAL_PC_WORLD_ASSIGNS_ATOM] THEN
  MP_TAC(ISPECL [`beal_sm_series (Z:beal_sm)`; `W:beal_sm_world`;
    `si:beal_sector`;
    `\z. beal_prof_shape_xgroup S (beal_sm_r (Z:beal_sm) z)`;
    `vec 0:real^2`; `x:beal_sm_value`] BEAL_PC_WORLD_HAS_TAP) THEN
  ASM_REWRITE_TAC[BEAL_PROF_SHAPE_XGROUP] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SMT_TAC[BEAL_PC_WORLD_HAS_MONO; BEAL_CONE_UP_ZERO;
    BEAL_PC_PROBE_TAP_MONO; BEAL_LM_G_UP_LE; BEAL_SM_ZOOMING_TAP_LE_WIN]);;

(* ------------------------------------------------------------------------- *)
(* The product rule (with the Bose laws).                                    *)
(* ------------------------------------------------------------------------- *)

let BEAL_SM_ZOOMING_READ_BILIN = prove
 (`!(k:K ring) v kappa (Z:beal_sm) si sj (D:beal_cut) S S' S'' u v' a f g h
    be A x y.
        beal_sm_scaled_model k v kappa Z /\
        beal_prof_radial u f /\
        beal_prof_radial v' g /\
        beal_prof_radial a h /\
        a <= u /\
        a <= v' /\
        beal_cone_sector_le si (beal_cut_i D) /\
        beal_cone_sector_le sj (beal_cut_i D) /\
        beal_prof_energy_le si sj (beal_cut_j D) f g h /\
        beal_prof_shape_bilin S S' S'' be /\
        beal_pc_envs A /\
        (!z c. c IN beal_cone_env_carrier (A z)
               ==> x z c IN beal_prof_shape_x S (beal_sm_r Z z)) /\
        (!z c. c IN beal_cone_env_carrier (A z)
               ==> y z c IN beal_prof_shape_x S' (beal_sm_r Z z)) /\
        eventually (\z. beal_cone_env_typed (A z) si (x z)) (beal_sm_uu Z) /\
        eventually (\z. beal_cone_env_typed (A z) sj (y z)) (beal_sm_uu Z) /\
        eventually
         (\z. beal_cone_env_typed (A z) (beal_cut_i D)
                (\c. beal_prof_shape_bilin_xf S S' S'' be (beal_sm_r Z z)
                       (x z c) (y z c)))
         (beal_sm_uu Z)
        ==> beal_pc_read_le
              (beal_pc_probe_read (beal_sm_series Z) (beal_cut_i D)
                 (\z. beal_prof_shape_xgroup S'' (beal_sm_r Z z)) A
                 (beal_sm_view Z D S'' a h)
                 (\z c. beal_prof_shape_bilin_xf S S' S'' be (beal_sm_r Z z)
                          (x z c) (y z c)))
              (beal_pc_read_sup
                 (beal_pc_probe_read (beal_sm_series Z) si
                    (\z. beal_prof_shape_xgroup S (beal_sm_r Z z)) A
                    (beal_sm_win Z si S u f) x)
                 (beal_pc_probe_read (beal_sm_series Z) sj
                    (\z. beal_prof_shape_xgroup S' (beal_sm_r Z z)) A
                    (beal_sm_win Z sj S' v' g) y))`,
  let uu = `beal_sm_uu (Z:beal_sm)` in
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_SM_ZOOMING_PACK_TYPING) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_LAB) THEN
  SUBGOAL_THEN
   `!z c. c IN beal_cone_env_carrier ((A:beal_sm_iota->beal_env) z)
          ==> beal_prof_shape_bilin_xf S S' S'' be (beal_sm_r (Z:beal_sm) z)
                (x z c) (y z c) IN
              beal_prof_shape_x S'' (beal_sm_r Z z)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_PROF_SHAPE_BILIN_XF_IN]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC(map
   (fun l -> MATCH_MP (REWRITE_RULE[IMP_CONJ] l) th)
   [BEAL_SM_ZOOMING_READ_VIEW; BEAL_SM_ZOOMING_READ_WIN]) THEN
   ASM_SIMP_TAC[GSYM BEAL_PC_READ_PACK_SUP; MATCH_MP (REWRITE_RULE[IMP_CONJ]
     BEAL_SM_ZOOMING_LAB_READ) th] THEN
   MATCH_MP_TAC BEAL_PC_READ_PACK_MONO THEN
   ASM_SIMP_TAC[BEAL_PC_READ_SUP;
     MATCH_MP (REWRITE_RULE[IMP_CONJ] BEAL_SM_ZOOMING_LAB_READ) th]) THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (free_in uu o concl))) THEN
  REWRITE_TAC[BEAL_SM_EVENTUALLY_IFF; IMP_IMP; GSYM EVENTUALLY_AND] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `i:I` THEN REWRITE_TAC[EVENTUALLY_AND] THEN STRIP_TAC THEN
  REWRITE_TAC[beal_sm_zooming_frame; beal_sm_r] THEN
  MATCH_MP_TAC(REWRITE_RULE[] (INST
   [`\j:(B)beal_lm_iota. (x:beal_sm_iota->idx->idx) (i,j)`,
    `x:(B)beal_lm_iota->idx->idx`;
    `\j:(B)beal_lm_iota. (y:beal_sm_iota->idx->idx) (i,j)`,
    `y:(B)beal_lm_iota->idx->idx`;
    `tr_arith_fin_place_res_prime (k:K ring) v`,`p:num`]
   (SPEC_ALL BEAL_LM_H_READ_PRODUCT_LE))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[beal_sm_r; FORALL_PAIR_THM; beal_pc_envs]) THEN
  ASM_SIMP_TAC[beal_pc_envs; BEAL_SM_ZOOMING_RADIAL; beal_sm_zooming_phys;
    BEAL_PROF_ENERGY_LE_DILATE; BEAL_SM_B_POS]);;

(* the letters of a product of two atoms (for BEAL_SM_ZOOMING_HAS_BILIN):    *)
(* the projections are typed at the sectors of the atoms, and a function of  *)
(* both letters is typed at every sector above both                          *)
let BEAL_SM_ZOOMING_PROD_ATOM_TYPED = prove
 (`!si sj sk X Y (ff:idx->idx->C).
        beal_cone_sector_le si sk /\ beal_cone_sector_le sj sk
        ==> beal_cone_env_typed
              (beal_cone_env_prod (beal_cone_env_atom si X)
                                  (beal_cone_env_atom sj Y)) si ixfst /\
            beal_cone_env_typed
              (beal_cone_env_prod (beal_cone_env_atom si X)
                                  (beal_cone_env_atom sj Y)) sj ixsnd /\
            beal_cone_env_typed
              (beal_cone_env_prod (beal_cone_env_atom si X)
                                  (beal_cone_env_atom sj Y)) sk
              (\c. ff (ixfst c) (ixsnd c))`,
  ASM_SMT_TAC[beal_cone_env_typed; BEAL_CONE_ENVIRONMENT_PROD_REL; BEAL_CONE_ENV_ATOM;
    BEAL_CONE_SECTOR_LE_REFL]);;

let BEAL_SM_ZOOMING_HAS_BILIN = prove
 (`!(k:K ring) v kappa (Z:beal_sm) W si sj (D:beal_cut) S S' S'' u v' a f g h
    be x y.
        beal_sm_scaled_model k v kappa Z /\
        beal_prof_radial u f /\
        beal_prof_radial v' g /\
        beal_prof_radial a h /\
        a <= u /\
        a <= v' /\
        beal_cone_sector_le si (beal_cut_i D) /\
        beal_cone_sector_le sj (beal_cut_i D) /\
        beal_prof_energy_le si sj (beal_cut_j D) f g h /\
        beal_prof_shape_bilin S S' S'' be /\
        &0 <= a /\
        beal_pc_world_has W (beal_sm_win Z si S u f) x /\
        beal_pc_world_has W (beal_sm_win Z sj S' v' g) y
        ==> beal_pc_world_has W (beal_sm_view Z D S'' a h)
              (\z w. beal_prof_shape_bilin_xf S S' S'' be (beal_sm_r Z z)
                       (x z w) (y z w))`,
  let aa =
   `\z:beal_sm_iota.
       beal_cone_env_prod
         (beal_cone_env_atom si (beal_prof_shape_x S (beal_sm_r (Z:beal_sm) z)))
         (beal_cone_env_atom sj (beal_prof_shape_x S' (beal_sm_r Z z)))`
  and xy =
   `\(z:beal_sm_iota) (w:beal_sm_samples).
       ixpair ((x:beal_sm_value) z w)
              ((y:beal_sm_value) z w)`
  and ww = `W:beal_sm_world` in
  let norm = [BEAL_CONE_ENV_PROD; BEAL_CONE_ENV_ATOM; BEAL_PROF_SHAPE_XGROUP;
              EVENTUALLY_TRUE; BEAL_SM_ZOOMING_PROD_ATOM_TYPED] in
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_WIN) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_VIEW) THEN
  FIRST_ASSUM(fun sm ->
    let l = MATCH_MP (REWRITE_RULE[IMP_CONJ] BEAL_SM_WIN_NORMAL) sm in
    EVERY_ASSUM(fun th ->
      try STRIP_ASSUME_TAC(MATCH_MP l th) with Failure _ -> ALL_TAC)) THEN
  SUBGOAL_THEN
   `beal_pc_world_assigns (beal_sm_series (Z:beal_sm))
      (W:beal_sm_world)
      (\z. beal_cone_env_atom si (beal_prof_shape_x S (beal_sm_r Z z)))
      (x:beal_sm_value) /\
    beal_pc_world_assigns (beal_sm_series (Z:beal_sm)) W
      (\z. beal_cone_env_atom sj (beal_prof_shape_x S' (beal_sm_r Z z)))
      (y:beal_sm_value)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[BEAL_SM_ZOOMING_ASSIGN; REAL_LE_TRANS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!z c. c IN ixprod (beal_prof_shape_x S (beal_sm_r (Z:beal_sm) z))
                       (beal_prof_shape_x S' (beal_sm_r Z z))
           ==> ixfst c IN beal_prof_shape_x S (beal_sm_r Z z)) /\
    (!z c. c IN ixprod (beal_prof_shape_x S (beal_sm_r (Z:beal_sm) z))
                       (beal_prof_shape_x S' (beal_sm_r Z z))
           ==> ixsnd c IN beal_prof_shape_x S' (beal_sm_r Z z)) /\
    (!z c. c IN ixprod (beal_prof_shape_x S (beal_sm_r (Z:beal_sm) z))
                       (beal_prof_shape_x S' (beal_sm_r Z z))
           ==> beal_prof_shape_bilin_xf S S' S'' be (beal_sm_r Z z)
                 (ixfst c) (ixsnd c) IN
               beal_prof_shape_x S'' (beal_sm_r Z z))`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[TR_BASIC_IXPROD_FST_SND; BEAL_PROF_SHAPE_BILIN_XF_IN];
    ALL_TAC] THEN
  SUBGOAL_THEN (mk_comb(`beal_pc_envs:(beal_sm_iota->beal_env)->bool`,aa))
  ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_pc_envs; BEAL_CONE_ENV_PROD; BEAL_CONE_ENV_ATOM;
     TR_BASIC_IXPROD_EQ_EMPTY; BEAL_PROF_SHAPE_X_NONEMPTY; TR_BASIC_FINITE_IXPROD;
     BEAL_PROF_SHAPE_X_FINITE; BEAL_SM_R_FINITE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`; `si:beal_sector`;
    `sj:beal_sector`; `D:beal_cut`; `S:beal_shape`; `S':beal_shape`;
    `S'':beal_shape`; `u:real`; `v':real`; `a:real`; `f:real->real`;
    `g:real->real`; `h:real->real`; `be:beal_shape_bilin`; aa;
    `\z:beal_sm_iota. ixfst`; `\z:beal_sm_iota. ixsnd`]
   BEAL_SM_ZOOMING_READ_BILIN) THEN
  ASM_SIMP_TAC norm THEN
  REWRITE_TAC[BEAL_PC_READ_LE_IFF; BEAL_PC_WORLD_SEES_SUP] THEN
  DISCH_THEN(MP_TAC o SPECL [ww; xy]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[beal_pc_val]) THEN
  ASM_SIMP_TAC(norm @ [BEAL_PC_WORLD_SEES_READ; BEAL_PC_WORLD_ASSIGNS_PROD;
    beal_pc_val; TR_BASIC_IXPAIR_IN_IXPROD; TR_BASIC_IXPAIR; ETA_AX]));;

(* The profile product rule: one of the rules of the window laws *)
let BEAL_SM_ZOOMING_HAS_VIEW_BILIN_MIXED = prove
 (`!(k:K ring) v kappa (Z:beal_sm) W si sj (D:beal_cut) S S' S'' u v' a f g h
    be x y.
        beal_sm_scaled_model k v kappa Z /\
        beal_prof_radial u f /\
        beal_prof_radial v' g /\
        beal_prof_radial a h /\
        a <= u /\
        a <= v' /\
        beal_cone_sector_le si (beal_cut_i D) /\
        beal_cone_sector_le sj (beal_cut_i D) /\
        beal_prof_energy_le si sj (beal_cut_j D) f g h /\
        beal_prof_shape_bilin S S' S'' be /\
        beal_pc_world_has W (beal_sm_win Z si S u f) x /\
        beal_pc_world_has W (beal_sm_win Z sj S' v' g) y
        ==> beal_pc_world_has W (beal_sm_view Z D S'' a h)
              (\z w. beal_prof_shape_bilin_xf S S' S'' be (beal_sm_r Z z)
                       (x z w) (y z w))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BEAL_SM_ZOOMING_HAS_VIEW_UNSHIFT THEN
  MAP_EVERY EXISTS_TAC [`k:K ring`; `v:K->bool`; `kappa:real`; `--a:real`] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC BEAL_SM_ZOOMING_HAS_BILIN THEN
  MAP_EVERY EXISTS_TAC
   [`k:K ring`; `v:K->bool`; `kappa:real`; `si:beal_sector`; `sj:beal_sector`;
    `u + --a:real`; `v' + --a:real`; `\r:real. (f:real->real) r + --a`;
    `\r:real. (g:real->real) r + --a`] THEN
  ASM_SIMP_TAC[BEAL_PROF_RADIAL_SHIFT; BEAL_SM_ZOOMING_HAS_WIN_SHIFT;
    BEAL_PROF_ENERGY_LE_ADD; BEAL_PROF_ENERGY_LE_CONST] THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Frobenius (with the Bose laws).                                           *)
(* ------------------------------------------------------------------------- *)

(* A profile that is low for kappa times the logarithm of the residue prime  *)
(* is low, in physical frequencies, for the valuation of the residue prime   *)
(* in every laboratory                                                       *)
let BEAL_SM_ZOOMING_LOW_PHYS = prove
 (`!(k:K ring) v kappa (Z:beal_sm) a f i.
        beal_sm_scaled_model k v kappa Z /\
        (!r. &0 < r
             ==> r * (f r - a) <=
                 kappa * log(&(tr_arith_fin_place_res_prime k v)))
        ==> !r. &0 < r
                ==> r * (beal_sm_zooming_phys Z i f r - a) <=
                    --(log (beal_cone_pm_av (beal_lm_pm (beal_sm_lab Z i))
                         (ring_of_num
                            (beal_cone_pm_ring (beal_lm_pm (beal_sm_lab Z i)))
                            (tr_arith_fin_place_res_prime k v))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_FIN_PLACE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_RES_PRIME) THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `i:I` o MATCH_MP BEAL_SM_B_POS) THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `i:I` o MATCH_MP BEAL_SM_T_POS) THEN
  ABBREV_TAC `p = tr_arith_fin_place_res_prime (k:K ring) v` THEN
  SUBGOAL_THEN `&1 <= &p /\ &0 < &p` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_GE_2];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_cone_pm_av (beal_lm_pm (beal_sm_lab (Z:beal_sm) i))
      (ring_of_num (beal_cone_pm_ring (beal_lm_pm (beal_sm_lab Z i))) p) =
    inv (&p) rpow (beal_sm_t Z i)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[BEAL_SM_LAB_RING; RING_HOMOMORPHISM_RING_OF_NUM; BEAL_SM_EMB; BEAL_SM_AV_EMB;
     RING_OF_NUM; TR_ARITH_FIN_PLACE_ABV_RES_PRIME];
    ALL_TAC] THEN
  ASM_SIMP_TAC[LOG_RPOW; REAL_LT_INV_EQ; LOG_INV; beal_sm_zooming_phys] THEN
  MATCH_MP_TAC REAL_LE_LCANCEL_IMP THEN
  EXISTS_TAC `beal_sm_b (Z:beal_sm) i` THEN ASM_REWRITE_TAC[] THEN
  TRANS_TAC REAL_LE_TRANS `kappa * log(&p)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LT_MUL];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `b * --(t * --l) = (b * t) * l`] THEN
  ASM_SMT_TAC[REAL_LE_RMUL; LOG_POS; BEAL_SM_BT_EQ; REAL_LT_MUL]);;

let BEAL_SM_ZOOMING_READ_FROB = prove
 (`!(k:K ring) v kappa (Z:beal_sm) si a f (q:num) A x.
        beal_sm_scaled_model k v kappa Z /\
        beal_prof_radial a f /\
        (!r. &0 < r
             ==> r * (f r - a) <=
                 kappa * log(&(tr_arith_fin_place_res_prime k v))) /\
        (?n:num. q = tr_arith_fin_place_res_prime k v EXP n) /\
        beal_pc_envs A /\
        (!z c. c IN beal_cone_env_carrier (A z)
               ==> x z c IN ring_carrier (beal_sm_r Z z)) /\
        eventually (\z. beal_cone_env_typed (A z) si (x z)) (beal_sm_uu Z)
        ==> beal_pc_read_le
              (beal_pc_probe_read (beal_sm_series Z) si
                 (\z. ring_additive_group (beal_sm_r Z z)) A
                 (beal_sm_win Z si Beal_shape_id a f)
                 (\z c. ring_pow (beal_sm_r Z z) (x z c) q))
              (beal_pc_probe_read (beal_sm_series Z) si
                 (\z. ring_additive_group (beal_sm_r Z z)) A
                 (beal_sm_win Z si Beal_shape_id a (\r. f (&q * r))) x)`,
  let uu = `beal_sm_uu (Z:beal_sm)` in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_SM_ZOOMING_PACK_TYPING) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_LAB) THEN
  SUBGOAL_THEN
   `eventually (\z. beal_cone_env_typed ((A:beal_sm_iota->beal_env) z) si
                      (\c. ring_pow (beal_sm_r (Z:beal_sm) z)
                             ((x:beal_sm_iota->idx->idx) z c) q))
               (beal_sm_uu Z)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[EVENTUALLY_MONO; beal_cone_env_typed];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    let id l = REWRITE_RULE[BEAL_PROF_SHAPE_ID_X] (INST
     [`Beal_shape_id`,`S:beal_shape`]
     (SPEC_ALL(MATCH_MP (REWRITE_RULE[IMP_CONJ] l) th))) in
    ASM_SIMP_TAC[RING_POW; id BEAL_SM_ZOOMING_READ_WIN] THEN
    MATCH_MP_TAC BEAL_PC_READ_PACK_MONO THEN
    ASM_SIMP_TAC[RING_POW; id BEAL_SM_ZOOMING_LAB_READ] THEN
    MP_TAC(id BEAL_SM_ZOOMING_LAB_READ)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `!(i:I) a' f'.
         beal_pc_probe (beal_lm_series (beal_sm_lab (Z:beal_sm) i)) si
           (\j. ring_additive_group (beal_lm_r (beal_sm_lab Z i) j))
           (beal_sm_zooming_frame Z i si Beal_shape_id a' f')`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`i:I`; `si:beal_sector`; `Beal_shape_id`; `a':real`;
      `f':real->real`]) THEN
    REWRITE_TAC[BEAL_PROF_SHAPE_ID_X; beal_lm_series];
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (free_in uu o concl))) THEN
  REWRITE_TAC[BEAL_SM_EVENTUALLY_IFF; IMP_IMP; GSYM EVENTUALLY_AND] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `i:I` THEN REWRITE_TAC[EVENTUALLY_AND; beal_sm_r] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `i:I` o MATCH_MP BEAL_SM_LAB) THEN
  REWRITE_TAC[BEAL_PC_READ_LE_IFF] THEN
  MAP_EVERY X_GEN_TAC
   [`W:(B,(B)beal_lm_iota)beal_pc_world`; `y:beal_lm_value`] THEN
  DISCH_THEN(LABEL_TAC "sees") THEN
  SUBGOAL_THEN
   `beal_pc_val
     (\j. beal_cone_env_carrier ((A:beal_sm_iota->beal_env) (i:I,j)))
     (y:beal_lm_value)` ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_READ_NORMAL; beal_pc_world_sees]; ALL_TAC] THEN
  REMOVE_THEN "sees" MP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[beal_sm_r; FORALL_PAIR_THM; beal_pc_envs]) THEN
  ASM_SIMP_TAC[BEAL_PC_WORLD_SEES_READ; BEAL_LM_SERIES_CLAUSES; beal_pc_envs;
    RING_ADDITIVE_GROUP; RING_POW; BEAL_LM_SERIES; beal_sm_zooming_frame;
    BEAL_SM_ZOOMING_PHYS_DILATE] THEN
  DISCH_TAC THEN
  MATCH_MP_TAC BEAL_LM_H_HAS_RASTER_FROB THEN
  EXISTS_TAC `tr_arith_fin_place_res_prime (k:K ring) v` THEN
  ASM_SIMP_TAC[beal_lm_h_low] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_SM_ZOOMING_RADIAL];
    MATCH_MP_TAC BEAL_SM_ZOOMING_LOW_PHYS THEN
    EXISTS_TAC `kappa:real` THEN ASM_SIMP_TAC[]]);;

let BEAL_SM_ZOOMING_POW_POS_REAL = prove
 (`!(k:K ring) v kappa (Z:beal_sm) (q:num).
        beal_sm_scaled_model k v kappa Z /\
        (?n:num. q = tr_arith_fin_place_res_prime k v EXP n)
        ==> &0 < &q`,
  ASM_SMT_TAC[EXP_LT_0; PRIME_IMP_NZ; BEAL_SM_RES_PRIME]);;

let BEAL_SM_ZOOMING_HAS_FROB = prove
 (`!(k:K ring) v kappa (Z:beal_sm) W si a f (q:num) x.
        beal_sm_scaled_model k v kappa Z /\
        beal_prof_radial a f /\
        (!r. &0 < r
             ==> r * (f r - a) <=
                 kappa * log(&(tr_arith_fin_place_res_prime k v))) /\
        (?n:num. q = tr_arith_fin_place_res_prime k v EXP n) /\
        &0 <= a /\
        beal_pc_world_has W
          (beal_sm_win Z si Beal_shape_id a (\r. f (&q * r))) x
        ==> beal_pc_world_has W (beal_sm_win Z si Beal_shape_id a f)
              (\z w. ring_pow (beal_sm_r Z z) (x z w) q)`,
  let norm = [BEAL_CONE_ENV_ATOM; BEAL_CONE_ENV_TYPED_ATOM; EVENTUALLY_TRUE;
              beal_pc_envs; RING_CARRIER_NONEMPTY; BEAL_SM_R_FINITE] in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[BEAL_PROF_SHAPE_ID_X] o
    SPECL [`si:beal_sector`; `Beal_shape_id`] o MATCH_MP BEAL_SM_WIN) THEN
  FIRST_ASSUM(fun sm -> FIRST_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[BEAL_PROF_SHAPE_ID_X] o
    MATCH_MP (MATCH_MP (REWRITE_RULE[IMP_CONJ] BEAL_SM_WIN_NORMAL) sm))) THEN
  MP_TAC(INST
   [`Beal_shape_id`,`S:beal_shape`;
    `\r:real. (f:real->real) (&q * r)`,`f:real->real`]
   (SPEC_ALL BEAL_SM_ZOOMING_ASSIGN)) THEN
  ASM_SIMP_TAC[BEAL_PROF_SHAPE_ID_X; BEAL_PROF_RADIAL_DILATE;
    BEAL_SM_ZOOMING_POW_POS_REAL] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`; `si:beal_sector`;
    `a:real`; `f:real->real`; `q:num`;
    `\z. beal_cone_env_atom si (ring_carrier (beal_sm_r (Z:beal_sm) z))`;
    `\(z:beal_sm_iota) (c:idx). c`] BEAL_SM_ZOOMING_READ_FROB) THEN
  ASM_SIMP_TAC norm THEN REWRITE_TAC[BEAL_PC_READ_LE_IFF] THEN
  DISCH_THEN(MP_TAC o SPECL [`W:beal_sm_world`; `x:beal_sm_value`]) THEN
  ASM_SIMP_TAC(norm @ [BEAL_PC_WORLD_SEES_READ; RING_ADDITIVE_GROUP; RING_POW;
    ETA_AX]));;

(* The Frobenius rule: one of the rules of the window laws                   *)
let BEAL_SM_ZOOMING_HAS_WIN_FROB = prove
 (`!(k:K ring) v kappa (Z:beal_sm) W si a f (q:num) x.
        beal_sm_scaled_model k v kappa Z /\
        beal_prof_radial a f /\
        (!r. &0 < r
             ==> r * (f r - a) <=
                 kappa * log(&(tr_arith_fin_place_res_prime k v))) /\
        (?n:num. q = tr_arith_fin_place_res_prime k v EXP n) /\
        beal_pc_world_has W
          (beal_sm_win Z si Beal_shape_id a (\r. f (&q * r))) x
        ==> beal_pc_world_has W (beal_sm_win Z si Beal_shape_id a f)
              (\z w. ring_pow (beal_sm_r Z z) (x z w) q)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
  ASM_SIMP_TAC[GSYM(INST [`--a:real`,`t:real`]
    (SPEC_ALL BEAL_SM_ZOOMING_HAS_WIN_SHIFT)); BEAL_PROF_RADIAL_DILATE;
       BEAL_SM_ZOOMING_POW_POS_REAL] THEN
  DISCH_TAC THEN MATCH_MP_TAC BEAL_SM_ZOOMING_HAS_FROB THEN
  MAP_EVERY EXISTS_TAC [`k:K ring`; `v:K->bool`; `kappa:real`] THEN
  ASM_SIMP_TAC[BEAL_PROF_RADIAL_SHIFT] THEN
  ASM_SMT_TAC[]);;

type_invention_error := false;;
