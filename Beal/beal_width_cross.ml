(* ========================================================================= *)
(* The cross terms of the bilinear gate: a site that is cool on the left and *)
(* the right sector and hot on the middle one (BEAL_WIDTH_EXISTS_SITE); a    *)
(* side value tapped at widened height (beal_width_side); two side values    *)
(* combine to a value that has the mask of the middle sector at the mean     *)
(* height (BEAL_WIDTH_SIDE_COMBINE), and to an exact sector tap across the   *)
(* cut of the angle (BEAL_WIDTH_SIDE_COMBINE_EXACT).                         *)
(* Further: BEAL_WIDTH_WEIGHT_LB (a lemma for the site), the three conjuncts *)
(* of beal_width_side (BEAL_WIDTH_SIDE_NONNEG, _TYPED, _HIGH),               *)
(* BEAL_WIDTH_SIDE_LOWER (the height may be lowered), _FLOOR (a side value   *)
(* is at vec 0), _ALL (it is typed on beal_angle_all g).                     *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The series, worlds and values are those of the probe interface:         *)
(*   L:beal_series, W:beal_pc_world with beal_pc_world L W, and a world      *)
(*   value in a type X without finiteness is x:I->beal_pc_samples->X with X  *)
(*   a type variable, as for the polymorphic beal_pc_world_typed and         *)
(*   beal_pc_world_at. The plane is real^2, its origin vec 0, and r in the   *)
(*   left sector of g is r IN beal_cone_sector_set (beal_angle_left g).      *)
(* - beal_width_side L W g b s x is a conjunction of three conditions (the   *)
(*   series is an explicit argument, as for every predicate on worlds). It   *)
(*   does not contain beal_pc_world L W (beal_pc_world_typed and             *)
(*   beal_pc_world_at are not normalized either): the statements that need   *)
(*   them (BEAL_WIDTH_SIDE_LOWER, _FLOOR, _COMBINE, _COMBINE_EXACT) have     *)
(*   beal_pc_series L and beal_pc_world L W.                                 *)
(* - The mask of the middle sector at the height h is the probe              *)
(*   beal_pc_probe_mask L (beal_angle_all g) G (beal_angle_mid g) (vec 0)    *)
(*   (beal_cone_up h), with G:I->(idx)group and beal_pc_groups G.            *)
(* - The exact sector tap across the cut of the angle is                     *)
(*   beal_pc_world_has_tap_mod L k W (beal_angle_cut g) h 0 y of             *)
(*   Beal/beal_sector_tap_definitions.ml, with k:K ring and field k.         *)
(* - In BEAL_WIDTH_SIDE_COMBINE the map is f:I->X->Y->idx, with the          *)
(*   hypothesis that the value \i w. f i (x i w) (y i w) lies in the         *)
(*   carriers of G (the conclusion is a normalized probe). It is asked of    *)
(*   the composite only, not of f on all arguments:                          *)
(*   Beal/beal_width_prefixes.ml applies the theorem to maps that are typed  *)
(*   on the values of x and y only (clip of a product of two integers).      *)
(* - In BEAL_WIDTH_SIDE_COMBINE_EXACT likewise f:X->Y->K with the hypothesis *)
(*   that the value \i w. f (x i w) (y i w) is an integer of k (the          *)
(*   conclusion beal_pc_world_has_tap_mod is normalized).                    *)
(* Inputs: Beal/beal_width_gradient.ml (beal_width_widen and its lemmas),    *)
(* Beal/beal_sector_tap_basic.ml (beal_pc_world_has_tap_mod; through it the  *)
(* public constants and laws of the probe calculus), Beal/beal_angle.ml and  *)
(* Beal/beal_packet.ml (beal_angle_cut) through the first.                   *)
(* Used in Beal/beal_width_core.ml (BEAL_WIDTH_SIDE_COMBINE_EXACT,           *)
(* BEAL_WIDTH_SIDE_FLOOR) and Beal/beal_width_prefixes.ml                    *)
(* (BEAL_WIDTH_SIDE_COMBINE).                                                *)
(* BEAL_WIDTH_SIDE_COMBINE_EXACT is proved from BEAL_WIDTH_SIDE_COMBINE.     *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_width_gradient.ml";;
needs "Beal/beal_sector_tap_basic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The site.                                                                 *)
(* ------------------------------------------------------------------------- *)

let BEAL_WIDTH_WEIGHT_LB = prove
 (`!g x y r.
        x IN beal_cone_sector_set (beal_angle_left g) /\
        y IN beal_cone_sector_set (beal_angle_right g) /\
        r IN beal_cone_sector_set (beal_angle_mid g)
        ==> (&1 - beal_angle_eta g) / &2 <= (y - r) / (y - x) /\
            (&1 - beal_angle_eta g) / &2 <= (r - x) / (y - x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < y - x` ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_cone_sector_set; IN_REAL_INTERVAL;
     BEAL_ANGLE_LEFT_LT_RIGHT];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`g:beal_angle`; `x:real`; `y:real`; `r:real`; `(y - r) / (y - x)`;
    `(r - x) / (y - x)`; `&1`] BEAL_ANGLE_RADII) THEN
  ASM_REWRITE_TAC[REAL_POS; REAL_MUL_RID; IN_REAL_INTERVAL] THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `&0 < y - x` THEN CONV_TAC REAL_FIELD; SIMP_TAC[]]);;

let BEAL_WIDTH_EXISTS_SITE = prove
 (`!g s t h.
        &0 <= s /\ &0 <= t /\ &2 * h <= s + t
        ==> ?a:real^2.
              (!r. r IN beal_cone_sector_set (beal_angle_left g)
                   ==> beal_cone_temp r a <= beal_width_widen g s) /\
              (!r. r IN beal_cone_sector_set (beal_angle_right g)
                   ==> beal_cone_temp r a <= beal_width_widen g t) /\
              (!r. r IN beal_cone_sector_set (beal_angle_mid g)
                   ==> h <= beal_cone_temp r a)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `beal_angle_left g` BEAL_CONE_SECTOR_LT) THEN
  MP_TAC(SPEC `beal_angle_right g` BEAL_CONE_SECTOR_LT) THEN
  MP_TAC(SPEC_ALL BEAL_ANGLE_LEFT_LT_RIGHT) THEN
  MP_TAC(SPECL [`g:beal_angle`; `beal_cone_sector_lo (beal_angle_left g)`;
                `beal_cone_sector_lo (beal_angle_right g)`]
    BEAL_WIDTH_WEIGHT_LB) THEN
  MP_TAC(SPECL [`g:beal_angle`; `beal_cone_sector_hi (beal_angle_left g)`;
                `beal_cone_sector_hi (beal_angle_right g)`]
    BEAL_WIDTH_WEIGHT_LB) THEN
  REWRITE_TAC[BEAL_CONE_SECTOR_LO_MEM; BEAL_CONE_SECTOR_HI_MEM] THEN
  MP_TAC(SPEC_ALL BEAL_WIDTH_WIDEN_COMPENSATES) THEN
  MP_TAC(SPECL [`g:beal_angle`; `t:real`] BEAL_WIDTH_WIDEN_COMPENSATES) THEN
  MP_TAC(SPEC_ALL BEAL_WIDTH_LE_WIDEN) THEN
  MP_TAC(SPECL [`g:beal_angle`; `t:real`] BEAL_WIDTH_LE_WIDEN) THEN
  ASM_REWRITE_TAC[BEAL_CONE_SECTOR_MEM_IFF] THEN
  MAP_EVERY (fun (t,v) -> SPEC_TAC(t,v))
   [`beal_width_widen g s`,`ws:real`; `beal_width_widen g t`,`wt:real`;
    `beal_cone_sector_lo (beal_angle_left g)`,`ll:real`;
    `beal_cone_sector_hi (beal_angle_left g)`,`lh:real`;
    `beal_cone_sector_lo (beal_angle_right g)`,`rl:real`;
    `beal_cone_sector_hi (beal_angle_right g)`,`rh:real`;
    `beal_angle_eta g`,`eta:real`] THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  EXISTS_TAC
   `vector[ws * (-- &1 / (rl - ll)) + wt * (&1 / (rh - lh));
           ws * (rl / (rl - ll)) + wt * (-- lh / (rh - lh))]:real^2` THEN
  REWRITE_TAC[beal_cone_temp; VECTOR_2] THEN
  SUBGOAL_THEN
   `!r. (ws * (-- &1 / (rl - ll)) + wt * (&1 / (rh - lh))) * r +
        ws * (rl / (rl - ll)) + wt * (-- lh / (rh - lh)) =
        ws * ((rl - r) / (rl - ll)) + wt * ((r - lh) / (rh - lh))`
   (fun th -> REWRITE_TAC[th])
  THENL [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < rl - ll /\ &0 < rh - lh /\ &0 <= ws /\ &0 <= wt`
  STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THEN X_GEN_TAC `r:real` THEN STRIP_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH
     `ws * p <= ws * &1 /\ wt * q <= wt * &0 ==> ws * p + wt * q <= ws`) THEN
    ASM_SMT_TAC[REAL_LE_LMUL; REAL_LE_LDIV_EQ];
    MATCH_MP_TAC(REAL_ARITH
     `ws * p <= ws * &0 /\ wt * q <= wt * &1 ==> ws * p + wt * q <= wt`) THEN
    ASM_SMT_TAC[REAL_LE_LMUL; REAL_LE_LDIV_EQ];
    ASM_SMT_TAC[REAL_LE_LMUL]]);;

(* ------------------------------------------------------------------------- *)
(* A side value tapped at widened height: a conjunction of three conditions  *)
(* (BEAL_WIDTH_SIDE_NONNEG, _TYPED, _HIGH).                                  *)
(* ------------------------------------------------------------------------- *)

let beal_width_side = new_definition
 `beal_width_side (L:beal_series) (W:beal_pc_world) (g:beal_angle) (b:bool)
                  (s:real) (x:I->beal_pc_samples->X) <=>
    &0 <= s /\
    beal_pc_world_typed L W (beal_angle_side g b) x /\
    beal_pc_world_at L W (beal_cone_up (beal_width_widen g s)) x`;;

let BEAL_WIDTH_SIDE_NONNEG = prove
 (`!(L:beal_series) W g b s (x:I->beal_pc_samples->X).
        beal_width_side L W g b s x ==> &0 <= s`,
  SIMP_TAC[beal_width_side]);;

let BEAL_WIDTH_SIDE_TYPED = prove
 (`!(L:beal_series) W g b s (x:I->beal_pc_samples->X).
        beal_width_side L W g b s x
        ==> beal_pc_world_typed L W (beal_angle_side g b) x`,
  SIMP_TAC[beal_width_side]);;

let BEAL_WIDTH_SIDE_HIGH = prove
 (`!(L:beal_series) W g b s (x:I->beal_pc_samples->X).
        beal_width_side L W g b s x
        ==> beal_pc_world_at L W (beal_cone_up (beal_width_widen g s)) x`,
  SIMP_TAC[beal_width_side]);;

let BEAL_WIDTH_SIDE_LOWER = prove
 (`!(L:beal_series) W g b s t (x:I->beal_pc_samples->X).
        beal_pc_series L /\ beal_pc_world L W /\
        beal_width_side L W g b s x /\ &0 <= t /\ t <= s
        ==> beal_width_side L W g b t x`,
  ASM_SMT_TAC[beal_width_side; BEAL_PC_WORLD_AT_COOL; BEAL_CONE_TEMP_UP;
    BEAL_WIDTH_WIDEN_MONO]);;

let BEAL_WIDTH_SIDE_FLOOR = prove
 (`!(L:beal_series) W g b s (x:I->beal_pc_samples->X).
        beal_pc_series L /\ beal_pc_world L W /\
        beal_width_side L W g b s x
        ==> beal_pc_world_at L W (vec 0) x`,
  ASM_SMT_TAC[BEAL_WIDTH_SIDE_LOWER; beal_width_side; BEAL_WIDTH_WIDEN_ZERO;
    BEAL_CONE_UP_ZERO]);;

let BEAL_WIDTH_SIDE_ALL = prove
 (`!(L:beal_series) W g b s (x:I->beal_pc_samples->X).
        beal_width_side L W g b s x
        ==> beal_pc_world_typed L W (beal_angle_all g) x`,
  ASM_SMT_TAC[beal_width_side; BEAL_PC_WORLD_TYPED_MONO; BEAL_ANGLE_SIDE_LE]);;

let BEAL_WIDTH_SIDE_COMBINE = prove
 (`!(L:beal_series) W g s t h (x:I->beal_pc_samples->X)
    (y:I->beal_pc_samples->Y) (G:I->(idx)group) (f:I->X->Y->idx).
        beal_pc_series L /\ beal_pc_world L W /\
        beal_width_side L W g F s x /\ beal_width_side L W g T t y /\
        &2 * h <= s + t /\
        beal_pc_groups G /\
        (!i w. f i (x i w) (y i w) IN group_carrier (G i))
        ==> beal_pc_world_has W
              (beal_pc_probe_mask L (beal_angle_all g) G (beal_angle_mid g)
                                  (vec 0) (beal_cone_up h))
              (\i w. f i (x i w) (y i w))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_WIDTH_EXISTS_SITE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_WIDTH_SIDE_NONNEG]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:real^2` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `beal_pc_world_at L W a (x:I->beal_pc_samples->X) /\
    beal_pc_world_at L W a (y:I->beal_pc_samples->Y)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_WORLD_AT_COOL_ON; BEAL_CONE_TEMP_UP;
      BEAL_ANGLE_SIDE_FALSE; BEAL_WIDTH_SIDE_HIGH; BEAL_WIDTH_SIDE_TYPED;
      BEAL_ANGLE_SIDE_TRUE];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PC_WORLD_HAS_MONO THEN
  EXISTS_TAC
   `beal_pc_probe_mask (L:beal_series) (beal_angle_all g) (G:I->(idx)group)
                       (beal_angle_mid g) (vec 0) a` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC BEAL_PC_PROBE_MASK_MONO THEN
    ASM_REWRITE_TAC[BEAL_ANGLE_MID_LE; BEAL_CONE_TEMP_UP]] THEN
  REWRITE_TAC[beal_pc_probe_mask] THEN
  ASM_SMT_TAC[BEAL_PC_WORLD_HAS_CHANGE_FOCUS; BEAL_PC_PROBE_TAP;
    BEAL_ANGLE_MID_LE; BEAL_PC_PROBE_FOCUS_TAP; BEAL_PC_WORLD_HAS_TAP;
    beal_pc_val; BEAL_PC_WORLD_TYPED_MAP2; BEAL_WIDTH_SIDE_ALL;
    BEAL_PC_WORLD_AT_MAP2; BEAL_WIDTH_SIDE_FLOOR]);;

let BEAL_WIDTH_SIDE_COMBINE_EXACT = prove
 (`!(L:beal_series) (k:K ring) W g s t h (x:I->beal_pc_samples->X)
    (y:I->beal_pc_samples->Y) (f:X->Y->K).
        beal_pc_series L /\ field k /\ beal_pc_world L W /\
        beal_width_side L W g F s x /\ beal_width_side L W g T t y /\
        &2 * h <= s + t /\
        (!i w. f (x i w) (y i w) IN ring_carrier (ring_of_integers k))
        ==> beal_pc_world_has_tap_mod L k W (beal_angle_cut g) h 0
              (\i w. f (x i w) (y i w))`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[beal_pc_world_has_tap_mod; BEAL_ANGLE_CUT_I;
                  BEAL_ANGLE_CUT_J] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_PC_WORLD_TYPED_MAP2; BEAL_WIDTH_SIDE_ALL];
    ASM_SIMP_TAC[BEAL_PC_WORLD_AT_MAP2; BEAL_WIDTH_SIDE_FLOOR];
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`L:beal_series`; `W:beal_pc_world`; `g:beal_angle`; `s:real`;
      `t:real`; `h:real`; `x:I->beal_pc_samples->X`;
      `y:I->beal_pc_samples->Y`; `G:I->(idx)group`;
      `\(i:I) (a:X) (b:Y). (ph:I->K->idx) i ((f:X->Y->K) a b)`]
     BEAL_WIDTH_SIDE_COMBINE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT GEN_TAC THEN
    UNDISCH_TAC
     `!i:I. group_homomorphism
              (ring_additive_group (ring_of_integers (k:K ring)),G i)
              ((ph:I->K->idx) i)` THEN
    ASM_SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
      RING_ADDITIVE_GROUP]]);;

type_invention_error := false;;
