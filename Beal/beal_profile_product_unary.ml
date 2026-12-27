(* ========================================================================= *)
(* The dilation beal_lm_h_re d f of a profile, the law beal_lm_h_law of a    *)
(* family of additive maps between two shapes that rescales the frequency    *)
(* by the degree d, its consequences for the pulls of rasters (an            *)
(* inequality always, an equality when the pull of the queries of slope one  *)
(* is exact), and the two cases: homogeneous unary maps of shapes and        *)
(* bilinear maps at a fixed argument.                                        *)
(*                                                                           *)
(*   beal_lm_h_re d f : real->real      the dilation \r. f (d * r)           *)
(*                                      (BEAL_LM_H_RE_LINE)                  *)
(*   beal_lm_h_law Lm S S' si d ph      the law, a conjunction of three      *)
(*                                      conditions (BEAL_LM_H_LAW_POS,       *)
(*                                      _PULL, _HOMOGENEOUS)                 *)
(* The theorems: BEAL_LM_H_LAW_HAS_LINE, _TENT_LE, _LSC_LE, _LE, _PIECE,     *)
(* _RADIAL_PIECEWISE, _EQ; BEAL_LM_H_SCORE_POW, BEAL_LM_H_RESCALE,           *)
(* BEAL_LM_H_UNARY_LAW, BEAL_LM_H_RASTER_PULL_UNARY_LE, _RASTER_PULL_UNARY,  *)
(* _RASTER_PULL_BILIN_LE.                                                    *)
(*                                                                           *)
(* Encoding (as Beal/beal_profile_raster_basic.ml,                           *)
(* Beal/beal_profile_raster_laws.ml and                                      *)
(* Beal/beal_profile_product_transfer.ml).                                   *)
(* - The two shapes of a law are S (the domain of the maps) and S' (their    *)
(*   target; T is a HOL constant); the rasters are beal_lm_raster Lm si S    *)
(*   and beal_lm_raster Lm si S'.                                            *)
(* - The family of additive maps is ph:(B)beal_lm_iota->idx->idx with the    *)
(*   typing hypothesis, at EVERY index,                                      *)
(*     !i. group_homomorphism (beal_prof_shape_xgroup S (beal_lm_r Lm i),    *)
(*                             beal_prof_shape_xgroup S' (beal_lm_r Lm i))   *)
(*                            (ph i).                                        *)
(*   The pull of a raster Q a f on S' along ph is                            *)
(*   beal_pc_probe_pull (series) si (family of S) (family of S') (Q a f)     *)
(*   (beal_cone_up a) ph: the probe on the family of S', the map from the    *)
(*   family of S, the result on the family of S.                             *)
(* - The law is the predicate beal_lm_h_law Lm S S' si d ph on the data      *)
(*   (si, d, ph) of one model, the conjunction of three conditions with one  *)
(*   projection for each; the model and the two shapes come first. It has    *)
(*   NO typing conjunct: the typing of ph is the separate hypothesis above   *)
(*   in every statement with a law, and the conclusion of                    *)
(*   BEAL_LM_H_UNARY_LAW is the predicate alone (the typing of its maps is   *)
(*   BEAL_PROF_SHAPE_UNARY_XF, of the bilinear ones                          *)
(*   BEAL_PROF_SHAPE_BILIN_XF). In the third condition x ranges over         *)
(*   beal_prof_shape_x S (beal_lm_r Lm i).                                   *)
(* - beal_lm_h_re d f unfolds to (\r. f (d * r)) (its definition), the form  *)
(*   of the dilations of Beal/beal_profile_radial.ml and of the conjuncts    *)
(*   of beal_sm_window_laws on the pulls along unary maps                    *)
(*   (BEAL_SM_WINDOW_LAWS_WIN_PULL_UNARY_LE, _WIN_PULL_UNARY of              *)
(*   Beal/beal_profile_rules.ml).                                            *)
(* - The tent is (\r. min (beal_lm_g_line a b s r) (beal_lm_g_line a h (--s) *)
(*   r)), the form of Beal/beal_profile_raster_density.ml.                   *)
(* - That f is lower semicontinuous is written out as there: !x y. y < f x   *)
(*   ==> ?de. &0 < de /\ !x'. abs (x' - x) < de ==> y < f x'.                *)
(* - The piecewise function is (\r. if r IN s then f r else g r); that s     *)
(*   is measurable is real_lebesgue_measurable s.                            *)
(* - A homogeneous unary map of shapes is g with                             *)
(*   beal_prof_shape_unary m n S S' g, with the family of maps               *)
(*   (\i. beal_prof_shape_unary_xf S S' g (beal_lm_r Lm i)); that it         *)
(*   reflects is beal_prof_shape_unary_reflects (:B) m n S S' g (at the      *)
(*   arena type, as in BEAL_LM_QUERY_LAWS_PULL_QUERY_UNARY and               *)
(*   BEAL_SM_WINDOW_LAWS_WIN_PULL_UNARY). A bilinear map of shapes is g      *)
(*   with beal_prof_shape_bilin S S' S'' g (the letters of                   *)
(*   BEAL_SM_WINDOW_LAWS_WIN_PULL_BILIN_LE), the fixed argument is c with    *)
(*   !i. c i IN beal_prof_shape_x S (beal_lm_r Lm i), and the family of      *)
(*   maps is (\i. beal_prof_shape_bilin_xf S S' S'' g (beal_lm_r Lm i)       *)
(*   (c i)).                                                                 *)
(* - The power c ^ n in the arena is                                         *)
(*   ring_pow (beal_cone_pm_ring (beal_lm_pm Lm)) c n; the casts of the      *)
(*   natural numbers m, n are &m, &n.                                        *)
(* - BEAL_LM_H_RESCALE: the three variables are real numbers and are         *)
(*   annotated (it holds for all reals, inv (&0) = &0).                      *)
(* - BEAL_LM_H_RASTER_PULL_BILIN_LE: c is typed at every index.              *)
(* The Bose laws: the statements have the typing only                        *)
(* (beal_lm_local_model p Lm). The file has the needs line of                *)
(* Beal/beal_bose_existence.ml: the proofs of BEAL_LM_H_UNARY_LAW,           *)
(* BEAL_LM_H_RASTER_PULL_UNARY and _RASTER_PULL_BILIN_LE cite                *)
(* BEAL_BOSE_LAWS.                                                           *)
(* Proofs. BEAL_LM_H_LAW_HAS_LINE: BEAL_LM_RASTER_LINE, BEAL_LM_H_LAW_PULL   *)
(* and BEAL_PC_WORLD_HAS_PULL. BEAL_LM_H_SCORE_POW: induction from           *)
(* BEAL_LM_G_SCORE_MUL and BEAL_LM_G_SCORE_ONE. BEAL_LM_H_UNARY_LAW:         *)
(* BEAL_BOSE_LAWS (the conjunct BEAL_LM_QUERY_LAWS_PULL_QUERY_UNARY_LE       *)
(* through BEAL_LM_H_RESCALE; for the third condition                        *)
(* BEAL_LM_G_EXISTS_SCORE, BEAL_LM_H_SCORE_POW, BEAL_LM_EVENTUALLY_MEM_S,    *)
(* BEAL_LM_RED_POW and BEAL_PROF_SHAPE_UNARY_F_SCALE on the codes).          *)
(* BEAL_LM_H_RASTER_PULL_UNARY_LE: from BEAL_LM_H_UNARY_LAW and              *)
(* BEAL_LM_H_LAW_LE. BEAL_LM_H_RASTER_PULL_UNARY: from BEAL_LM_H_UNARY_LAW,  *)
(* BEAL_LM_H_LAW_EQ and BEAL_LM_QUERY_LAWS_PULL_QUERY_UNARY (it gives the    *)
(* hypothesis of BEAL_LM_H_LAW_EQ). BEAL_LM_H_RASTER_PULL_BILIN_LE: the law  *)
(* of degree one of a bilinear map at a fixed argument                       *)
(* (BEAL_LM_QUERY_LAWS_HAS_QUERY_BILIN with BEAL_PC_WORLD_HAS_CONST,         *)
(* BEAL_LM_G_TAP_LE_Q, BEAL_LM_G_EXISTS_SCORE,                               *)
(* BEAL_PROF_SHAPE_BILIN_SCALE_R on the codes), then BEAL_LM_H_LAW_LE. The   *)
(* five theorems on a law that are analysis: BEAL_LM_H_LAW_TENT_LE (from     *)
(* BEAL_LM_EVENTUAL_TRANSFER_LINES), _LSC_LE (BEAL_LM_G_APPROX_OF_LOCAL,     *)
(* BEAL_LM_G_LOCAL_TENT, BEAL_PC_WORLD_HAS_OF_APPROX), _LE                   *)
(* (BEAL_LM_G_EXISTS_LSC, BEAL_PC_PROBE_DEFECT_LE_ZERO,                      *)
(* BEAL_PC_PROBE_DEFECT_MONO), _PIECE (BEAL_PC_PROBE_MODULAR), _EQ           *)
(* (BEAL_LM_G_APPROX_OF_COUNTABLE over the rational heights).                *)
(* Lemmas (prefix BEAL_LM_H_UNARY_): _HOM_SUB, _GROUP_DIV (group facts),     *)
(* _CONTEXT (the                                                             *)
(* typing facts of a local model used with the laws of the probe             *)
(* calculus), _MAP (a family of homomorphisms on carriers, values and        *)
(* taps), _RADIAL_RE, _LSC_RE (dilations of radial and of lower              *)
(* semicontinuous profiles), _MEASURABLE_LE, _LE_OF_COST (P <= Q for two     *)
(* screens when rasters of profiles of small cost lie between them: the      *)
(* defect argument of _LE and _EQ), _MODULAR_LE (the cancellation by the     *)
(* modular law in _PIECE).                                                   *)
(* Inputs: Beal/beal_profile_product_transfer.ml; the Bose laws of           *)
(* Beal/beal_bose_existence.ml.                                              *)
(* Used in Beal/beal_profile_zoom_scale.ml (BEAL_LM_H_RASTER_PULL_UNARY_LE,  *)
(* _RASTER_PULL_UNARY, _RASTER_PULL_BILIN_LE) and                            *)
(* Beal/beal_profile_product_frobenius.ml (the first two).                   *)
(* Arithmetic priority: real. The natural number variables m, n are          *)
(* annotated in every binder; m, n of BEAL_LM_H_RESCALE are real.            *)
(* ========================================================================= *)
(* Pruned for this repository: 28 of the 29 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_profile_product_transfer.ml";;
needs "Beal/beal_bose_existence.ml";;       (* the Bose laws *)
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Dilations of profiles.                                                    *)
(* ------------------------------------------------------------------------- *)

(* The dilation of a profile                                                 *)
let beal_lm_h_re = new_definition
 `beal_lm_h_re (d:real) (f:real->real) = \r. f (d * r)`;;

let BEAL_LM_H_RE_LINE = prove
 (`!a b s d.
           beal_lm_h_re d (beal_lm_g_line a b s) = beal_lm_g_line a b (s / d)`,
  REWRITE_TAC[beal_lm_h_re; BEAL_LM_G_LINE; real_div;
            REAL_INV_MUL; REAL_MUL_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* The law: a family of additive maps that rescales the frequency by the     *)
(* degree d.                                                                 *)
(* ------------------------------------------------------------------------- *)

(* The law of rescale degree d (BEAL_LM_H_LAW_POS, _PULL, _HOMOGENEOUS)      *)
let beal_lm_h_law = new_definition
 `beal_lm_h_law (Lm:beal_lm) (S:beal_shape) (S':beal_shape) (si:beal_sector)
                (d:real) (ph:(B)beal_lm_iota->idx->idx) <=>
    &0 < d /\
    (!a b s.
        &0 < s
        ==> beal_pc_probe_le
              (beal_pc_probe_pull (beal_lm_series Lm) si
                 (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                 (\i. beal_prof_shape_xgroup S' (beal_lm_r Lm i))
                 (beal_lm_g_q Lm si S' a b s) (beal_cone_up a) ph)
              (beal_lm_g_q Lm si S a b (s / d))) /\
    (!k. &0 < k
         ==> ?c c'. beal_lm_g_score Lm c k /\
                    beal_lm_g_score Lm c' (k / d) /\
                    eventually
                     (\i. !x. x IN beal_prof_shape_x S (beal_lm_r Lm i)
                              ==> ph i (beal_lm_g_sc Lm S c' i x) =
                                  beal_lm_g_sc Lm S' c i (ph i x))
                     beal_lm_u)`;;

let BEAL_LM_H_LAW_POS = prove
 (`!(Lm:beal_lm) S S' si d ph.
           beal_lm_h_law Lm S S' si d ph
           ==> &0 < d`,
  SIMP_TAC[beal_lm_h_law]);;

let BEAL_LM_H_LAW_PULL = prove
 (`!(Lm:beal_lm) S S' si d ph a b s.
           beal_lm_h_law Lm S S' si d ph /\
           &0 < s
           ==> beal_pc_probe_le
                 (beal_pc_probe_pull (beal_lm_series Lm) si
                  (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                  (\i. beal_prof_shape_xgroup S' (beal_lm_r Lm i)) (beal_lm_g_q Lm si S' a b s)
                  (beal_cone_up a) ph)
                 (beal_lm_g_q Lm si S a b (s / d))`,
  SIMP_TAC[beal_lm_h_law]);;

let BEAL_LM_H_LAW_HOMOGENEOUS = prove
 (`!(Lm:beal_lm) S S' si d ph k.
           beal_lm_h_law Lm S S' si d ph /\
           &0 < k
           ==> ?c c'. beal_lm_g_score Lm c k /\ beal_lm_g_score Lm c' (k / d) /\ eventually
                 (\i. !x. x IN beal_prof_shape_x S (beal_lm_r Lm i) ==> ph i
                  (beal_lm_g_sc Lm S c' i x) = beal_lm_g_sc Lm S' c i (ph i x))
                 beal_lm_u`,
  SIMP_TAC[beal_lm_h_law]);;

let BEAL_LM_H_LAW_HAS_LINE = prove
 (`!p (Lm:beal_lm) S S' si d ph a s b W x.
           beal_lm_local_model p Lm /\
           (!i. group_homomorphism
            (beal_prof_shape_xgroup S (beal_lm_r Lm i) ,beal_prof_shape_xgroup S' (beal_lm_r Lm i))
            (ph i)) /\
           beal_lm_h_law Lm S S' si d ph /\
           &0 < s /\
           beal_pc_world_has W (beal_lm_raster Lm si S a (beal_lm_g_line a b (s / d))) x
           ==> beal_pc_world_has W (beal_lm_raster Lm si S' a (beal_lm_g_line a b s))
                 (\i w. ph i (x i w))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_H_LAW_POS) THEN
  ASM_SIMP_TAC[BEAL_LM_RASTER_LINE] THEN
  UNDISCH_TAC
 `beal_pc_world_has W
    (beal_lm_raster (Lm:beal_lm) si S a (beal_lm_g_line a b (s / d))) x` THEN
  ASM_SIMP_TAC[BEAL_LM_RASTER_LINE; REAL_LT_DIV] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL BEAL_LM_H_LAW_PULL) THEN
  ASM_SMT_TAC[beal_pc_probe_le; beal_pc_world_has; BEAL_PC_WORLD_HAS_PULL; BEAL_LM_SERIES;
    BEAL_LM_QUERY_GROUPS; BEAL_LM_G_Q; beal_lm_screen]);;

let BEAL_LM_H_UNARY_HOM_SUB = prove
 (`!(G:A group) (H:C group) f x y.
        group_homomorphism (G,H) f /\
        x IN group_carrier G /\ y IN group_carrier G
        ==> f (group_mul G x (group_inv G y)) =
            group_mul H (f x) (group_inv H (f y)) /\
            f x IN group_carrier H /\
            group_mul H (f x) (group_inv H (f y)) IN group_carrier H`,
  ASM_SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE; GROUP_INV; GROUP_MUL]);;

let BEAL_LM_H_UNARY_GROUP_DIV = prove
 (`!(G:A group) a b.
        a IN group_carrier G /\ b IN group_carrier G
        ==> group_mul G a (group_inv G b) IN group_carrier G`,
  SIMP_TAC[GROUP_MUL; GROUP_INV]);;

let BEAL_LM_H_UNARY_CONTEXT = prove
 (`!p (Lm:beal_lm) si.
      beal_lm_local_model p Lm
      ==> beal_pc_series (beal_lm_series Lm) /\
          (!S. beal_pc_groups (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))) /\
          (!S a f. beal_pc_probe (beal_lm_series Lm) si
                     (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                     (beal_lm_raster Lm si S a f)) /\
          (!S a. beal_pc_probe (beal_lm_series Lm) si
                   (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                   (beal_pc_probe_tap (beal_lm_series Lm) si
                      (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) a)) /\
          (!S c i. group_homomorphism
                     (beal_prof_shape_xgroup S (beal_lm_r Lm i),
                      beal_prof_shape_xgroup S (beal_lm_r Lm i))
                     (beal_lm_g_sc Lm S c i)) /\
          (!S c i z. z IN beal_prof_shape_x S (beal_lm_r Lm i)
                     ==> beal_lm_g_sc Lm S c i z IN
                         beal_prof_shape_x S (beal_lm_r Lm i)) /\
          (!S P W z. beal_pc_probe (beal_lm_series Lm) si
                       (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) P /\
                     beal_pc_world_has W P z
                     ==> beal_pc_world (beal_lm_series Lm) W /\
                         beal_pc_val (\i. beal_prof_shape_x S (beal_lm_r Lm i)) z /\
                         beal_pc_world_typed (beal_lm_series Lm) W si z)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_G_TYPING) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[BEAL_LM_RASTER_SCREEN];
    ASM_MESON_TAC[GROUP_HOMOMORPHISM_IN_CARRIER; BEAL_PROF_SHAPE_XGROUP];
    REPEAT GEN_TAC THEN REWRITE_TAC[beal_pc_world_has] THEN
    DISCH_THEN(MP_TAC o MATCH_MP BEAL_PC_PROBE_NORMAL) THEN
    REWRITE_TAC[BEAL_PROF_SHAPE_XGROUP]]);;

let BEAL_LM_H_UNARY_MAP = prove
 (`!p (Lm:beal_lm) si S S' ph.
      beal_lm_local_model p Lm /\
      (!i. group_homomorphism
            (beal_prof_shape_xgroup S (beal_lm_r Lm i),
             beal_prof_shape_xgroup S' (beal_lm_r Lm i)) (ph i))
      ==> (!i z. z IN beal_prof_shape_x S (beal_lm_r Lm i)
                 ==> ph i z IN beal_prof_shape_x S' (beal_lm_r Lm i)) /\
          (!(x:(B)beal_lm_iota->Z->idx).
                 beal_pc_val (\i. beal_prof_shape_x S (beal_lm_r Lm i)) x
                 ==> beal_pc_val (\i. beal_prof_shape_x S' (beal_lm_r Lm i))
                       (\i w. ph i (x i w))) /\
          (!W a x. beal_pc_world_has W
                     (beal_pc_probe_tap (beal_lm_series Lm) si
                        (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) a) x
                   ==> beal_pc_world_has W
                         (beal_pc_probe_tap (beal_lm_series Lm) si
                            (\i. beal_prof_shape_xgroup S' (beal_lm_r Lm i)) a)
                         (\i w. ph i (x i w)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `si:beal_sector` o
    MATCH_MP BEAL_LM_H_UNARY_CONTEXT) THEN
  SUBGOAL_THEN
   `!i z. z IN beal_prof_shape_x S (beal_lm_r (Lm:beal_lm) i)
          ==> (ph:(B)beal_lm_iota->idx->idx) i z IN
              beal_prof_shape_x S' (beal_lm_r Lm i)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[GROUP_HOMOMORPHISM_IN_CARRIER; BEAL_PROF_SHAPE_XGROUP]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[beal_pc_val]; ALL_TAC] THEN
  (* the pull of the tap is the tap *)
  ASM_SMT_TAC[BEAL_PC_WORLD_HAS_PULL; BEAL_PC_PROBE_PULL_TAP]);;

let BEAL_LM_H_LAW_TENT_LE = prove
 (`!p (Lm:beal_lm) S S' si d ph a s b h.
           beal_lm_local_model p Lm /\
           (!i. group_homomorphism
            (beal_prof_shape_xgroup S (beal_lm_r Lm i) ,beal_prof_shape_xgroup S' (beal_lm_r Lm i))
            (ph i)) /\
           beal_lm_h_law Lm S S' si d ph /\
           &0 < s
           ==> beal_pc_probe_le
                 (beal_pc_probe_pull (beal_lm_series Lm) si
                  (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                  (\i. beal_prof_shape_xgroup S' (beal_lm_r Lm i))
                  (beal_lm_raster Lm si S' a
                   (\r. min (beal_lm_g_line a b s r) (beal_lm_g_line a h (--s) r)))
                  (beal_cone_up a) ph)
                 (beal_lm_raster Lm si S a
                  (beal_lm_h_re d (\r. min (beal_lm_g_line a b s r) (beal_lm_g_line a h (--s) r))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_H_LAW_POS) THEN
  SUBGOAL_THEN
   `beal_lm_h_re d (\r. min (beal_lm_g_line a b s r) (beal_lm_g_line a h (--s) r)) =
    (\r. min (beal_lm_g_line a b (s / d) r) (beal_lm_g_line a h (--s / d) r))`
  SUBST1_TAC THENL
   [REWRITE_TAC[beal_lm_h_re; BEAL_LM_G_LINE; real_div;
                REAL_INV_MUL; REAL_MUL_ASSOC];
    ALL_TAC] THEN
  MP_TAC(INST [`s + &1`,`k:real`] (SPEC_ALL BEAL_LM_H_LAW_HOMOGENEOUS)) THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < s ==> &0 < s + &1`] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:B` (X_CHOOSE_THEN `c':B` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `S':beal_shape`;
                 `a:real`; `b:real`; `s:real`; `--s:real`; `c:B`; `s + &1`;
                 `h:real`] BEAL_LM_EVENTUAL_TRANSFER_LINES) THEN
  MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `S:beal_shape`;
                 `a:real`; `b:real`; `s / d`; `--s / d`; `c':B`; `(s + &1) / d`;
                 `h:real`] BEAL_LM_EVENTUAL_TRANSFER_LINES) THEN
  ASM_SIMP_TAC[REAL_LT_DIV; REAL_ARITH `&0 < s ==> &0 < --s + s + &1`;
    REAL_ARITH `--s / d + (s + &1) / d = (--s + s + &1) / d`; IMP_IMP; GSYM EVENTUALLY_AND] THEN
  DISCH_THEN(MP_TAC o MATCH_MP EVENTUALLY_HAPPENS) THEN
  REWRITE_TAC[TRIVIAL_LIMIT_AT_NEGINFINITY] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:real`
    (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (SUBST1_TAC o SYM))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `si:beal_sector` o
    MATCH_MP BEAL_LM_H_UNARY_CONTEXT) THEN
  MP_TAC(INST_TYPE [`:(B,(B)beal_lm_iota)beal_pc_samples`,`:Z`]
    (SPEC_ALL BEAL_LM_H_UNARY_MAP)) THEN
  MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `S:beal_shape`; `S':beal_shape`;
                 `si:beal_sector`; `d:real`; `ph:(B)beal_lm_iota->idx->idx`]
    BEAL_LM_H_LAW_HAS_LINE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[BEAL_PC_PROBE_LE_IFF; BEAL_PC_WORLD_HAS_SUP] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN
   `beal_pc_val (\i. beal_prof_shape_x S (beal_lm_r (Lm:beal_lm) i)) (x:beal_lm_value)`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_PC_WORLD_HAS_TRANSFER; BEAL_PROF_SHAPE_XGROUP] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:beal_lm_value` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `beal_pc_val (\i. beal_prof_shape_x S (beal_lm_r (Lm:beal_lm) i)) (y:beal_lm_value)`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_PC_WORLD_HAS_PULL; BEAL_PC_PROBE_SUP; BEAL_PC_PROBE_TRANSFER;
    BEAL_PC_WORLD_HAS_SUP; BEAL_PC_WORLD_HAS_TRANSFER; BEAL_PROF_SHAPE_XGROUP] THEN
  EXISTS_TAC
   `\i (w:(B,(B)beal_lm_iota)beal_pc_samples).
        (ph:(B)beal_lm_iota->idx->idx) i (y i w)` THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < s ==> &0 < --s + s + &1`] THEN
  MATCH_MP_TAC BEAL_PC_WORLD_HAS_CONGR THEN
  MAP_EVERY EXISTS_TAC
   [`beal_lm_series (Lm:beal_lm)`; `si:beal_sector`;
    `\i. beal_prof_shape_xgroup S' (beal_lm_r (Lm:beal_lm) i)`;
    `\i (w:(B,(B)beal_lm_iota)beal_pc_samples).
        (ph:(B)beal_lm_iota->idx->idx) i
          (beal_pc_val_sub (\i. beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) i)) x
             (\i w. beal_lm_g_sc Lm S c' i (y i w)) i w)`] THEN
  ASM_SIMP_TAC[BEAL_LM_SERIES_CLAUSES; BEAL_PROF_SHAPE_XGROUP; ETA_AX] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[beal_pc_val; beal_pc_val_sub] THEN
    ASM_SMT_TAC[BEAL_LM_H_UNARY_GROUP_DIV; BEAL_PROF_SHAPE_XGROUP; beal_pc_val];
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ_ALT] EVENTUALLY_MONO)) THEN
    X_GEN_TAC `i:(B)beal_lm_iota` THEN REWRITE_TAC[] THEN DISCH_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; beal_pc_val_sub] THEN
    ASM_SMT_TAC[BEAL_LM_H_UNARY_HOM_SUB; beal_pc_val; BEAL_PROF_SHAPE_XGROUP]]);;

let BEAL_LM_H_UNARY_RADIAL_RE = prove
 (`!a d f. beal_prof_radial a f /\ &0 < d
           ==> beal_prof_radial a (beal_lm_h_re d f)`,
  REWRITE_TAC[beal_lm_h_re; BEAL_PROF_RADIAL_DILATE]);;

let BEAL_LM_H_LAW_LSC_LE = prove
 (`!p (Lm:beal_lm) S S' si d ph a f.
           beal_lm_local_model p Lm /\
           (!i. group_homomorphism
            (beal_prof_shape_xgroup S (beal_lm_r Lm i) ,beal_prof_shape_xgroup S' (beal_lm_r Lm i))
            (ph i)) /\
           beal_lm_h_law Lm S S' si d ph /\
           beal_prof_radial a f /\
           (!x y. y < f x ==> ?de. &0 < de /\ !x'. abs (x' - x) < de ==> y < f x')
           ==> beal_pc_probe_le
                 (beal_pc_probe_pull (beal_lm_series Lm) si
                  (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                  (\i. beal_prof_shape_xgroup S' (beal_lm_r Lm i)) (beal_lm_raster Lm si S' a f)
                  (beal_cone_up a) ph)
                 (beal_lm_raster Lm si S a (beal_lm_h_re d f))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_H_LAW_POS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `si:beal_sector` o
    MATCH_MP BEAL_LM_H_UNARY_CONTEXT) THEN
  MP_TAC(SPEC_ALL BEAL_LM_H_UNARY_MAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[BEAL_PC_PROBE_LE_IFF] THEN
  REPEAT GEN_TAC THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `beal_pc_world_has (W:(B,(B)beal_lm_iota)beal_pc_world)
      (beal_pc_probe_tap (beal_lm_series (Lm:beal_lm)) si
         (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) (beal_cone_up a)) x`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[BEAL_PC_WORLD_HAS_MONO; BEAL_LM_TAP_LE_RASTER;
                  BEAL_LM_H_UNARY_RADIAL_RE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_PC_WORLD_HAS_PULL] THEN
  MATCH_MP_TAC BEAL_PC_WORLD_HAS_OF_APPROX THEN
  MAP_EVERY EXISTS_TAC
   [`beal_lm_series (Lm:beal_lm)`; `si:beal_sector`;
    `\i. beal_prof_shape_xgroup S' (beal_lm_r (Lm:beal_lm) i)`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`beal_lm_mu_shape (Lm:beal_lm) si S' (&1)`; `a:real`; `f:real->real`;
    `\j:real->real.
        beal_pc_world_has (W:(B,(B)beal_lm_iota)beal_pc_world)
          (beal_lm_raster (Lm:beal_lm) si S' a j)
          (\i w. (ph:(B)beal_lm_iota->idx->idx) i (x i w))`;
    `e:real`] BEAL_LM_G_APPROX_OF_LOCAL) THEN
  ASM_SIMP_TAC[BEAL_LM_G_SPECTRUM_MU_SHAPE; BEAL_LM_RASTER_CONST] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`g1:real->real`; `g2:real->real`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[GSYM BEAL_LM_RASTER_SUP; BEAL_PC_WORLD_HAS_SUP];
      ALL_TAC] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL BEAL_LM_G_LOCAL_TENT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:real->real` (CONJUNCTS_THEN2
      (X_CHOOSE_THEN `b':real` (X_CHOOSE_THEN `h':real`
        (X_CHOOSE_THEN `s':real` (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM)))))
      STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `j:real->real` THEN
    MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `S:beal_shape`; `S':beal_shape`;
                   `si:beal_sector`; `d:real`; `ph:(B)beal_lm_iota->idx->idx`;
                   `a:real`; `s':real`; `b':real`; `h':real`]
      BEAL_LM_H_LAW_TENT_LE) THEN
    MP_TAC(ISPECL [`a:real`; `b':real`; `h':real`; `s':real`]
      BEAL_LM_G_RADIAL_TENT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    DISCH_THEN(MP_TAC o
      SPEC `beal_lm_raster (Lm:beal_lm) si S a (beal_lm_h_re d f)` o
      MATCH_MP (REWRITE_RULE[IMP_CONJ] BEAL_PC_PROBE_LE_TRANS)) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[BEAL_LM_RASTER_MONO; BEAL_LM_H_UNARY_RADIAL_RE; beal_lm_h_re; REAL_LT_MUL];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ_ALT] BEAL_PC_WORLD_HAS_MONO)) THEN
    ASM_SIMP_TAC[BEAL_PC_WORLD_HAS_PULL] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:real->real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `beal_lm_raster (Lm:beal_lm) si S' a j` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `S':beal_shape`;
                 `a:real`; `f:real->real`; `j:real->real`]
        BEAL_LM_RASTER_DEFECT) THEN
  ASM_REWRITE_TAC[BEAL_LM_SERIES_CLAUSES] THEN DISCH_TAC THEN
  BEAL_LM_G_COMPLETE_ASYM_TAC);;

let BEAL_LM_H_UNARY_LSC_RE = prove
 (`!d g. &0 < d /\
         (!x y. y < g x ==> ?de. &0 < de /\ !x'. abs (x' - x) < de ==> y < g x')
         ==> (!x y. y < beal_lm_h_re d g x
                    ==> ?de. &0 < de /\
                             !x'. abs (x' - x) < de ==> y < beal_lm_h_re d g x')`,
  REWRITE_TAC[beal_lm_h_re] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`d * x:real`; `y:real`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `de:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `de / d` THEN ASM_SMT_TAC[REAL_LT_DIV; REAL_SUB_LDISTRIB; REAL_ABS_MUL;
    REAL_LT_RDIV_EQ]);;

(* P <= Q for two screens when rasters of profiles of small cost lie between *)
let BEAL_LM_H_UNARY_LE_OF_COST = prove
 (`!p (Lm:beal_lm) si S a (P:beal_lm_screen) Q.
      beal_lm_local_model p Lm /\
      beal_lm_screen Lm si S P /\
      beal_lm_screen Lm si S Q /\
      (!e. &0 < e
           ==> ?f g. beal_prof_radial a f /\
                     beal_prof_radial a g /\
                     beal_pc_probe_le P (beal_lm_raster Lm si S a f) /\
                     beal_pc_probe_le (beal_lm_raster Lm si S a g) Q /\
                     beal_lm_g_cost (beal_lm_mu_shape Lm si S (&1)) f g <= e)
      ==> beal_pc_probe_le P Q`,
  REWRITE_TAC[beal_lm_screen] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_SERIES) THEN
  ASM_SIMP_TAC[GSYM BEAL_PC_PROBE_DEFECT_LE_ZERO; BEAL_LM_SERIES_CLAUSES] THEN
  MATCH_MP_TAC BEAL_ASYM_LE_OF_FORALL_LE_ADD_CONST THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN REWRITE_TAC[REAL_ADD_LID] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:real->real` (X_CHOOSE_THEN `g:real->real`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`beal_lm_series (Lm:beal_lm)`; `si:beal_sector`;
    `\i. beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) i)`;
    `P:beal_lm_screen`; `Q:beal_lm_screen`;
    `beal_lm_raster (Lm:beal_lm) si S a f`; `beal_lm_raster (Lm:beal_lm) si S a g`]
    BEAL_PC_PROBE_DEFECT_MONO) THEN
  MP_TAC(SPEC_ALL BEAL_LM_RASTER_DEFECT) THEN
  ASM_SIMP_TAC[BEAL_LM_RASTER_SCREEN; BEAL_LM_SERIES_CLAUSES] THEN
  REPEAT DISCH_TAC THEN BEAL_LM_G_COMPLETE_ASYM_TAC);;

let BEAL_LM_H_LAW_LE = prove
 (`!p (Lm:beal_lm) S S' si d ph a f.
           beal_lm_local_model p Lm /\
           (!i. group_homomorphism
            (beal_prof_shape_xgroup S (beal_lm_r Lm i) ,beal_prof_shape_xgroup S' (beal_lm_r Lm i))
            (ph i)) /\
           beal_lm_h_law Lm S S' si d ph /\
           beal_prof_radial a f
           ==> beal_pc_probe_le
                 (beal_pc_probe_pull (beal_lm_series Lm) si
                  (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                  (\i. beal_prof_shape_xgroup S' (beal_lm_r Lm i)) (beal_lm_raster Lm si S' a f)
                  (beal_cone_up a) ph)
                 (beal_lm_raster Lm si S a (beal_lm_h_re d f))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_H_LAW_POS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `si:beal_sector` o
    MATCH_MP BEAL_LM_H_UNARY_CONTEXT) THEN
  MATCH_MP_TAC BEAL_LM_H_UNARY_LE_OF_COST THEN
  MAP_EVERY EXISTS_TAC
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `S:beal_shape`; `a:real`] THEN
  ASM_SIMP_TAC[beal_lm_screen; BEAL_PC_PROBE_PULL] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`beal_lm_mu_shape (Lm:beal_lm) si S (&1)`; `a:real`;
                 `beal_lm_h_re d f`; `e:real`] BEAL_LM_G_EXISTS_LSC) THEN
  ASM_SIMP_TAC[BEAL_LM_G_SPECTRUM_MU_SHAPE; BEAL_LM_H_UNARY_RADIAL_RE] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:real->real` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`g:real->real`; `beal_lm_h_re d f`] THEN
  ASM_SIMP_TAC[BEAL_LM_H_UNARY_RADIAL_RE; BEAL_PC_PROBE_LE_REFL] THEN
  SUBGOAL_THEN `&0 < inv d /\ beal_lm_h_re d (beal_lm_h_re (inv d) g) = g`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_INV_EQ; beal_lm_h_re; FUN_EQ_THM; REAL_MUL_ASSOC;
                 REAL_MUL_LINV; REAL_LT_IMP_NZ; REAL_MUL_LID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `S:beal_shape`; `S':beal_shape`;
                 `si:beal_sector`; `d:real`; `ph:(B)beal_lm_iota->idx->idx`;
                 `a:real`; `beal_lm_h_re (inv d) g`] BEAL_LM_H_LAW_LSC_LE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_LM_H_UNARY_LSC_RE; BEAL_LM_H_UNARY_RADIAL_RE]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] BEAL_PC_PROBE_LE_TRANS) THEN
  MATCH_MP_TAC BEAL_PC_PROBE_PULL_MONO THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC BEAL_LM_RASTER_MONO THEN ASM_SMT_TAC[BEAL_LM_H_UNARY_RADIAL_RE; REAL_LT_MUL;
    beal_lm_h_re; REAL_MUL_ASSOC; REAL_MUL_RINV; REAL_MUL_LID]);;

(* R <= P by the modular law, from P <= R, R <= sup P Q and inf Q R <= P     *)
let BEAL_LM_H_UNARY_MODULAR_LE = prove
 (`!(L:beal_series) si X P Q R.
      beal_pc_series L /\
      beal_pc_probe L si X P /\
      beal_pc_probe L si X Q /\
      beal_pc_probe L si X R /\
      beal_pc_probe_le P R /\
      beal_pc_probe_le R (beal_pc_probe_sup P Q) /\
      beal_pc_probe_le (beal_pc_probe_inf X Q R) P
      ==> beal_pc_probe_le R P`,
  ASM_SMT_TAC[BEAL_PC_PROBE_MODULAR; BEAL_PC_PROBE_SUP_EQ_LEFT; BEAL_PC_PROBE_LE_INF;
    BEAL_PC_PROBE_SUP; BEAL_PC_PROBE_LE_REFL]);;

let BEAL_LM_H_LAW_PIECE = prove
 (`!p (Lm:beal_lm) S S' si d ph a f g h.
           beal_lm_local_model p Lm /\
           (!i. group_homomorphism
            (beal_prof_shape_xgroup S (beal_lm_r Lm i) ,beal_prof_shape_xgroup S' (beal_lm_r Lm i))
            (ph i)) /\
           beal_lm_h_law Lm S S' si d ph /\
           beal_prof_radial a f /\
           beal_prof_radial a g /\
           beal_prof_radial a h /\
           (!r. &0 < r ==> max (g r) (h r) = f r) /\
           (!r. &0 < r ==> min (g r) (h r) = a) /\
           beal_pc_probe_le (beal_lm_raster Lm si S a (beal_lm_h_re d f))
           (beal_pc_probe_pull (beal_lm_series Lm) si
            (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
            (\i. beal_prof_shape_xgroup S' (beal_lm_r Lm i)) (beal_lm_raster Lm si S' a f)
            (beal_cone_up a) ph)
           ==> beal_pc_probe_le (beal_lm_raster Lm si S a (beal_lm_h_re d g))
                 (beal_pc_probe_pull (beal_lm_series Lm) si
                  (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                  (\i. beal_prof_shape_xgroup S' (beal_lm_r Lm i)) (beal_lm_raster Lm si S' a g)
                  (beal_cone_up a) ph)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_H_LAW_POS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `si:beal_sector` o
    MATCH_MP BEAL_LM_H_UNARY_CONTEXT) THEN
  SUBGOAL_THEN
   `beal_prof_radial a (beal_lm_h_re d f) /\
    beal_prof_radial a (beal_lm_h_re d g) /\
    beal_prof_radial a (beal_lm_h_re d h)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_LM_H_UNARY_RADIAL_RE];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_LM_H_UNARY_MODULAR_LE THEN
  MAP_EVERY EXISTS_TAC
   [`beal_lm_series (Lm:beal_lm)`; `si:beal_sector`;
    `\i. beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) i)`;
    `beal_lm_raster (Lm:beal_lm) si S a (beal_lm_h_re d h)`] THEN
  ASM_SIMP_TAC[BEAL_PC_PROBE_PULL; BEAL_LM_H_LAW_LE; BEAL_LM_RASTER_INF] THEN
  CONJ_TAC THENL
   [TRANS_TAC BEAL_PC_PROBE_LE_TRANS `beal_lm_raster (Lm:beal_lm) si S a (beal_lm_h_re d f)` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[BEAL_LM_RASTER_MONO; beal_lm_h_re; REAL_LT_MUL];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ] BEAL_PC_PROBE_LE_TRANS)) THEN
    (* the pull of the raster of f is the sup of the two pulls *)
    SUBGOAL_THEN
     `beal_lm_raster (Lm:beal_lm) si S' a f =
      beal_pc_probe_sup (beal_lm_raster Lm si S' a g) (beal_lm_raster Lm si S' a h)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[BEAL_LM_RASTER_SUP] THEN
      MATCH_MP_TAC BEAL_LM_RASTER_CONGR THEN EXISTS_TAC `p:num` THEN
      ASM_SIMP_TAC[BEAL_PROF_RADIAL_SUP];
      ASM_SIMP_TAC[BEAL_PC_PROBE_PULL_SUP; BEAL_PC_PROBE_SUP_MONO;
                   BEAL_PC_PROBE_LE_REFL; BEAL_LM_H_LAW_LE]];
    (* the inf is the tap *)
    TRANS_TAC BEAL_PC_PROBE_LE_TRANS `beal_pc_probe_tap (beal_lm_series (Lm:beal_lm)) si (\i.
      beal_prof_shape_xgroup S (beal_lm_r Lm i)) (beal_cone_up a)` THEN
    ASM_SIMP_TAC[BEAL_PC_PROBE_TAP_LE_PULL] THEN
    MATCH_MP_TAC BEAL_LM_RASTER_LE_TAP THEN EXISTS_TAC `p:num` THEN
    ASM_SIMP_TAC[BEAL_PROF_RADIAL_INF; ETA_AX] THEN
    ASM_SMT_TAC[beal_lm_h_re; REAL_LT_MUL]]);;

let BEAL_LM_H_LAW_RADIAL_PIECEWISE = prove
 (`!a f g s.
           beal_prof_radial a f /\
           beal_prof_radial a g /\
           real_lebesgue_measurable s
           ==> beal_prof_radial a (\r. if r IN s then f r else g r)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_PROF_RADIAL_OF_LE THEN
  EXISTS_TAC `\r:real. max (f r) (g r)` THEN REPEAT CONJ_TAC THENL
 [MATCH_MP_TAC BEAL_PROF_RADIAL_SUP THEN ASM_REWRITE_TAC[];
  MATCH_MP_TAC REAL_MEASURABLE_ON_CASES THEN
  ASM_REWRITE_TAC[SET_RULE `{x:real | x IN s} = s`] THEN
  ASM_MESON_TAC[BEAL_PROF_RADIAL_MEASURABLE];
  ASM_SMT_TAC[BEAL_PROF_RADIAL_LE];
  ASM_SMT_TAC[]]);;

let BEAL_LM_H_UNARY_MEASURABLE_LE = prove
 (`!u f. u real_measurable_on (:real) /\ f real_measurable_on (:real)
         ==> real_lebesgue_measurable {r | u r <= f r}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\r:real. u r - f r) real_measurable_on (:real)` MP_TAC THENL
   [MATCH_MP_TAC REAL_MEASURABLE_ON_SUB THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [REAL_MEASURABLE_ON_PREIMAGE_HALFSPACE_LE] THEN
  DISCH_THEN(MP_TAC o SPEC `&0`) THEN
  REWRITE_TAC[REAL_ARITH `u - f <= &0 <=> u <= f`]);;

let BEAL_LM_H_LAW_EQ = prove
 (`!p (Lm:beal_lm) S S' si d ph a f.
           beal_lm_local_model p Lm /\
           (!i. group_homomorphism
            (beal_prof_shape_xgroup S (beal_lm_r Lm i) ,beal_prof_shape_xgroup S' (beal_lm_r Lm i))
            (ph i)) /\
           beal_lm_h_law Lm S S' si d ph /\
           beal_prof_radial a f /\
           (!b.
            (beal_pc_probe_pull (beal_lm_series Lm) si
             (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
             (\i. beal_prof_shape_xgroup S' (beal_lm_r Lm i)) (beal_lm_g_q Lm si S' a b (&1))
             (beal_cone_up a) ph)
            = (beal_lm_g_q Lm si S a b (&1 / d)))
           ==> (beal_pc_probe_pull (beal_lm_series Lm) si
                  (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                  (\i. beal_prof_shape_xgroup S' (beal_lm_r Lm i)) (beal_lm_raster Lm si S' a f)
                  (beal_cone_up a) ph)
                 = (beal_lm_raster Lm si S a (beal_lm_h_re d f))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_H_LAW_POS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `si:beal_sector` o
    MATCH_MP BEAL_LM_H_UNARY_CONTEXT) THEN
  MATCH_MP_TAC BEAL_PC_PROBE_LE_ANTISYM THEN
  ASM_SIMP_TAC[BEAL_LM_H_LAW_LE] THEN
  MATCH_MP_TAC BEAL_LM_H_UNARY_LE_OF_COST THEN
  MAP_EVERY EXISTS_TAC
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `S:beal_shape`; `a:real`] THEN
  ASM_SIMP_TAC[beal_lm_screen; BEAL_PC_PROBE_PULL] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`beal_lm_mu_shape (Lm:beal_lm) si S (&1)`; `a:real`; `beal_lm_h_re d f`;
    `\j:real->real.
        beal_pc_probe_le (beal_lm_raster (Lm:beal_lm) si S a j)
          (beal_pc_probe_pull (beal_lm_series Lm) si
             (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
             (\i. beal_prof_shape_xgroup S' (beal_lm_r Lm i))
             (beal_lm_raster Lm si S' a f) (beal_cone_up a) ph)`;
    `rational`;
    `\b:real. beal_lm_h_re d
        (\r. if r IN {r | beal_lm_g_line a b (&1) r <= f r}
             then beal_lm_g_line a b (&1) r else a)`;
    `e:real`] BEAL_LM_G_APPROX_OF_COUNTABLE) THEN
  ASM_SIMP_TAC[COUNTABLE_RATIONAL; BEAL_LM_G_SPECTRUM_MU_SHAPE;
               BEAL_LM_H_UNARY_RADIAL_RE] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`g1:real->real`; `g2:real->real`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[GSYM BEAL_LM_RASTER_SUP; BEAL_PC_PROBE_SUP_LE];
      ASM_SMT_TAC[IN; RATIONAL_NUM];
      X_GEN_TAC `b:real` THEN DISCH_TAC THEN
      SUBGOAL_THEN `beal_prof_radial a (beal_lm_g_line a b (&1))`
      ASSUME_TAC THENL
       [MATCH_MP_TAC BEAL_LM_G_RADIAL_LINE THEN REAL_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN
       `beal_prof_radial a
          (\r. if r IN {r | beal_lm_g_line a b (&1) r <= f r}
               then beal_lm_g_line a b (&1) r else a) /\
        beal_prof_radial a
          (\r. if r IN {r | beal_lm_g_line a b (&1) r <= f r}
               then a else beal_lm_g_line a b (&1) r)`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[BEAL_LM_H_LAW_RADIAL_PIECEWISE; BEAL_PROF_RADIAL_CONST; ETA_AX;
          BEAL_LM_H_UNARY_MEASURABLE_LE; BEAL_PROF_RADIAL_MEASURABLE];
        ALL_TAC] THEN
      ASM_SIMP_TAC[BEAL_LM_H_UNARY_RADIAL_RE] THEN
      TRANS_TAC BEAL_PC_PROBE_LE_TRANS `beal_pc_probe_pull (beal_lm_series (Lm:beal_lm)) si (\i.
        beal_prof_shape_xgroup S (beal_lm_r Lm i)) (\i. beal_prof_shape_xgroup S' (beal_lm_r Lm i))
        (beal_lm_raster Lm si S' a (\r. if r IN {r | beal_lm_g_line a b (&1) r <= f r} then
        beal_lm_g_line a b (&1) r else a)) (beal_cone_up a) ph` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC BEAL_LM_H_LAW_PIECE THEN
        MAP_EVERY EXISTS_TAC
         [`p:num`; `beal_lm_g_line a b (&1)`;
          `\r. if r IN {r | beal_lm_g_line a b (&1) r <= f r}
               then a else beal_lm_g_line a b (&1) r`] THEN
        ASM_SMT_TAC[BEAL_LM_G_LINE; BEAL_LM_H_RE_LINE; BEAL_LM_RASTER_LINE;
          REAL_LT_DIV; BEAL_PC_PROBE_LE_REFL];
        ASM_SMT_TAC[BEAL_PC_PROBE_PULL_MONO; BEAL_LM_RASTER_MONO; BEAL_PROF_RADIAL_LE]];
      REPEAT GEN_TAC THEN
      REWRITE_TAC[beal_lm_h_re; IN_ELIM_THM] THEN STRIP_TAC THEN
      MP_TAC(SPECL [`t + &1 / (d * r)`; `f(d * r:real) + &1 / (d * r)`]
        RATIONAL_BETWEEN) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC MONO_EXISTS THEN ASM_SMT_TAC[IN; BEAL_PROF_RADIAL_LE; BEAL_LM_G_LINE]];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_LM_H_UNARY_RADIAL_RE; BEAL_PC_PROBE_LE_REFL]);;

(* ------------------------------------------------------------------------- *)
(* The laws of unary and bilinear maps of shapes.                            *)
(* ------------------------------------------------------------------------- *)

let BEAL_LM_H_SCORE_POW = prove
 (`!p (Lm:beal_lm) c k (n:num).
           beal_lm_local_model p Lm /\
           beal_lm_g_score Lm c k
           ==> beal_lm_g_score Lm (ring_pow (beal_cone_pm_ring (beal_lm_pm Lm)) c n) (&n * k)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN STRIP_TAC THEN
  INDUCT_TAC THEN REWRITE_TAC[ring_pow; REAL_MUL_LZERO] THENL
 [ASM_SIMP_TAC[BEAL_LM_G_SCORE_ONE];
  ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUC; REAL_ARITH `(n + &1) * k = k + n * k`; BEAL_LM_G_SCORE_MUL]]);;

(* m, n are real numbers here                                                *)
let BEAL_LM_H_RESCALE = prove
 (`!(m:real) (n:real) (s:real).
           s / (n / m) = m * (s / n)`,
  REWRITE_TAC[real_div; REAL_INV_MUL; REAL_INV_INV] THEN REAL_ARITH_TAC);;

let BEAL_LM_H_UNARY_LAW = prove
 (`!p (Lm:beal_lm) si S S' (m:num) (n:num) g.
           beal_lm_local_model p Lm /\
           0 < m /\
           0 < n /\
           beal_prof_shape_unary m n S S' g
           ==> beal_lm_h_law Lm S S' si (&n / &m)
                 (\i. beal_prof_shape_unary_xf S S' g (beal_lm_r Lm i))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_BOSE_LAWS) THEN
  SUBGOAL_THEN `&0 < &m /\ &0 < &n` STRIP_ASSUME_TAC THENL
 [ASM_REWRITE_TAC[REAL_OF_NUM_LT]; ALL_TAC] THEN
  ASM_SIMP_TAC[beal_lm_h_law; REAL_LT_DIV] THEN CONJ_TAC THENL
 [ASM_SMT_TAC[BEAL_LM_BOSE_LAWS_TO_QUERY_LAWS; BEAL_LM_QUERY_LAWS_PULL_QUERY_UNARY_LE; REAL_LE_DIV;
   REAL_DIV_LMUL; beal_lm_g_q; BEAL_LM_H_RESCALE];
  ALL_TAC] THEN
  X_GEN_TAC `k:real` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `k / &n`] BEAL_LM_G_EXISTS_SCORE) THEN
  ASM_SIMP_TAC[REAL_LT_DIV] THEN DISCH_THEN(X_CHOOSE_TAC `c0:B`) THEN
  MAP_EVERY EXISTS_TAC
 [`ring_pow (beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm))) c0 n`;
  `ring_pow (beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm))) c0 m`] THEN
  REPEAT CONJ_TAC THENL
 [ASM_SMT_TAC[BEAL_LM_H_SCORE_POW; REAL_DIV_LMUL];
  ASM_SMT_TAC[BEAL_LM_H_SCORE_POW; BEAL_LM_H_RESCALE];
  ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `c0:B`] BEAL_LM_EVENTUALLY_MEM_S) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[BEAL_LM_G_SCORE_MEM]; ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `i:(B)beal_lm_iota` THEN REWRITE_TAC[] THEN DISCH_TAC THEN
  X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
  REWRITE_TAC[beal_lm_g_sc] THEN
  MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `i:(B)beal_lm_iota`; `c0:B`; `m:num`]
  BEAL_LM_RED_POW) THEN
  MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `i:(B)beal_lm_iota`; `c0:B`; `n:num`]
  BEAL_LM_RED_POW) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `i:(B)beal_lm_iota`; `c0:B`]
  BEAL_LM_RED) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `rho = beal_lm_red (Lm:beal_lm) i c0` THEN
  ABBREV_TAC `r = beal_lm_r (Lm:beal_lm) i` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`S:beal_shape`; `r:(idx)ring`; `ring_pow r (rho:idx) m`]
  BEAL_PROF_SHAPE_XSCALE) THEN
  MP_TAC(ISPECL [`S':beal_shape`; `r:(idx)ring`; `ring_pow r (rho:idx) n`]
  BEAL_PROF_SHAPE_XSCALE) THEN
  MP_TAC(SPEC_ALL BEAL_PROF_SHAPE_UNARY_XF) THEN
  ASM_SIMP_TAC[RING_POW] THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
            BEAL_PROF_SHAPE_XGROUP] THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(MESON[BEAL_PROF_SHAPE_CODE_VEC]
 `!S (r:(idx)ring) c c'.
      c IN beal_prof_shape_x S r /\ c' IN beal_prof_shape_x S r /\
      beal_prof_shape_vec S r c = beal_prof_shape_vec S r c'
      ==> c = c'`) THEN
  MAP_EVERY EXISTS_TAC [`S':beal_shape`; `r:(idx)ring`] THEN
  ASM_SMT_TAC[BEAL_PROF_SHAPE_UNARY_F_SCALE; BEAL_PROF_SHAPE_CODE_VEC]);;

let BEAL_LM_H_RASTER_PULL_UNARY_LE = prove
 (`!p (Lm:beal_lm) si S S' (m:num) (n:num) a f g.
           beal_lm_local_model p Lm /\
           0 < m /\
           0 < n /\
           beal_prof_radial a f /\
           beal_prof_shape_unary m n S S' g
           ==> beal_pc_probe_le
                 (beal_pc_probe_pull (beal_lm_series Lm) si
                  (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                  (\i. beal_prof_shape_xgroup S' (beal_lm_r Lm i)) (beal_lm_raster Lm si S' a f)
                  (beal_cone_up a) (\i. beal_prof_shape_unary_xf S S' g (beal_lm_r Lm i)))
                 (beal_lm_raster Lm si S a (\r. f (&n / &m * r)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
 [`p:num`; `Lm:beal_lm`; `S:beal_shape`; `S':beal_shape`; `si:beal_sector`;
  `&n / &m`;
  `(\i. beal_prof_shape_unary_xf S S' g (beal_lm_r (Lm:beal_lm) i))`;
  `a:real`; `f:real->real`] BEAL_LM_H_LAW_LE) THEN
  ASM_SIMP_TAC[beal_lm_h_re; BEAL_PROF_SHAPE_UNARY_XF; BEAL_LM_H_UNARY_LAW]);;

let BEAL_LM_H_RASTER_PULL_UNARY = prove
 (`!p (Lm:beal_lm) si S S' (m:num) (n:num) a f g.
           beal_lm_local_model p Lm /\
           0 < m /\
           0 < n /\
           beal_prof_radial a f /\
           beal_prof_shape_unary m n S S' g /\
           beal_prof_shape_unary_reflects (:B) m n S S' g
           ==> (beal_pc_probe_pull (beal_lm_series Lm) si
                  (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                  (\i. beal_prof_shape_xgroup S' (beal_lm_r Lm i)) (beal_lm_raster Lm si S' a f)
                  (beal_cone_up a) (\i. beal_prof_shape_unary_xf S S' g (beal_lm_r Lm i)))
                 = (beal_lm_raster Lm si S a (\r. f (&n / &m * r)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_BOSE_LAWS) THEN
  MP_TAC(ISPECL
 [`p:num`; `Lm:beal_lm`; `S:beal_shape`; `S':beal_shape`; `si:beal_sector`;
  `&n / &m`;
  `(\i. beal_prof_shape_unary_xf S S' g (beal_lm_r (Lm:beal_lm) i))`;
  `a:real`; `f:real->real`] BEAL_LM_H_LAW_EQ) THEN
  REWRITE_TAC[beal_lm_h_re] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[] THEN REPEAT CONJ_TAC THENL
 [ASM_SMT_TAC[BEAL_PROF_SHAPE_UNARY_XF];
  ASM_SIMP_TAC[BEAL_LM_H_UNARY_LAW];
  ASM_SMT_TAC[BEAL_LM_BOSE_LAWS_TO_QUERY_LAWS; BEAL_LM_QUERY_LAWS_PULL_QUERY_UNARY; REAL_LE_DIV;
    REAL_DIV_LMUL; beal_lm_g_q; BEAL_LM_H_RESCALE]]);;

let BEAL_LM_H_RASTER_PULL_BILIN_LE = prove
 (`!p (Lm:beal_lm) si S S' S'' a f g c.
           beal_lm_local_model p Lm /\
           beal_prof_radial a f /\
           beal_prof_shape_bilin S S' S'' g /\
           (!i. c i IN beal_prof_shape_x S (beal_lm_r Lm i))
           ==> beal_pc_probe_le
                 (beal_pc_probe_pull (beal_lm_series Lm) si
                  (\i. beal_prof_shape_xgroup S' (beal_lm_r Lm i))
                  (\i. beal_prof_shape_xgroup S'' (beal_lm_r Lm i)) (beal_lm_raster Lm si S'' a f)
                  (beal_cone_up a) (\i. beal_prof_shape_bilin_xf S S' S'' g (beal_lm_r Lm i) (c i)))
                 (beal_lm_raster Lm si S' a f)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_BOSE_LAWS_TO_QUERY_LAWS o
  MATCH_MP BEAL_BOSE_LAWS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_SERIES) THEN
  ABBREV_TAC
 `ph = \i. beal_prof_shape_bilin_xf S S' S'' g (beal_lm_r (Lm:beal_lm) i)
             ((c:(B)beal_lm_iota->idx) i)` THEN
  SUBGOAL_THEN
 `!i. group_homomorphism
        (beal_prof_shape_xgroup S' (beal_lm_r (Lm:beal_lm) i),
         beal_prof_shape_xgroup S'' (beal_lm_r Lm i))
        ((ph:(B)beal_lm_iota->idx->idx) i)`
  ASSUME_TAC THENL
 [ASM_SMT_TAC[BEAL_PROF_SHAPE_BILIN_XF];
  ALL_TAC] THEN
  MP_TAC(ISPECL
 [`p:num`; `Lm:beal_lm`; `S':beal_shape`; `S'':beal_shape`; `si:beal_sector`;
  `&1`; `ph:(B)beal_lm_iota->idx->idx`; `a:real`; `f:real->real`]
 BEAL_LM_H_LAW_LE) THEN
  REWRITE_TAC[beal_lm_h_re; REAL_MUL_LID; ETA_AX] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[beal_lm_h_law; REAL_LT_01; REAL_DIV_1] THEN
  CONJ_TAC THENL
 [REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[BEAL_PC_PROBE_LE_IFF] THEN
  REPEAT GEN_TAC THEN
  DISCH_TAC THEN
  ASM_SIMP_TAC[BEAL_PC_WORLD_HAS_PULL; BEAL_LM_QUERY_GROUPS;
               REWRITE_RULE[beal_lm_screen] BEAL_LM_G_Q] THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[BEAL_PC_WORLD_HAS_MONO; BEAL_LM_G_TAP_LE_Q; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`W:(B,(B)beal_lm_iota)beal_pc_world`; `si:beal_sector`; `S:beal_shape`;
    `S':beal_shape`; `S'':beal_shape`; `beal_cone_up a'`; `beal_cone_up b`;
    `&0`; `s:real`; `(\i w. c i):beal_lm_value`; `x:beal_lm_value`;
    `g:beal_shape_bilin`] o MATCH_MP BEAL_LM_QUERY_LAWS_HAS_QUERY_BILIN) THEN
  ASM_SIMP_TAC[REAL_LE_REFL; REAL_LT_IMP_LE; REAL_ADD_LID] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[beal_lm_g_q]) THEN
  ASM_REWRITE_TAC[beal_lm_g_q] THEN ANTS_TAC THENL
   [MATCH_MP_TAC BEAL_PC_WORLD_HAS_CONST THEN
    ASM_SMT_TAC[BEAL_PROF_SHAPE_XGROUP; BEAL_LM_QUERY; BEAL_PC_PROBE_NORMAL; beal_pc_world_has];
    EXPAND_TAC "ph" THEN REWRITE_TAC[]];
  X_GEN_TAC `k:real` THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL BEAL_LM_G_EXISTS_SCORE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `c0:B`) THEN
  MAP_EVERY EXISTS_TAC [`c0:B`; `c0:B`] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `i:(B)beal_lm_iota` THEN
  REWRITE_TAC[] THEN X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
  EXPAND_TAC "ph" THEN REWRITE_TAC[beal_lm_g_sc] THEN
  MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `i:(B)beal_lm_iota`; `c0:B`]
    BEAL_LM_RED) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `!i. (c:(B)beal_lm_iota->idx) i IN
        beal_prof_shape_x S (beal_lm_r (Lm:beal_lm) i)` THEN
  DISCH_THEN(MP_TAC o SPEC `i:(B)beal_lm_iota`) THEN
  ABBREV_TAC `rho = beal_lm_red (Lm:beal_lm) i c0` THEN
  ABBREV_TAC `r = beal_lm_r (Lm:beal_lm) i` THEN
  ABBREV_TAC `ci = (c:(B)beal_lm_iota->idx) i` THEN
  DISCH_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`S':beal_shape`; `r:(idx)ring`; `rho:idx`]
    BEAL_PROF_SHAPE_XSCALE) THEN
  MP_TAC(ISPECL [`S'':beal_shape`; `r:(idx)ring`; `rho:idx`]
    BEAL_PROF_SHAPE_XSCALE) THEN
  FIRST_ASSUM(MP_TAC o ISPECL [`r:(idx)ring`] o MATCH_MP BEAL_PROF_SHAPE_BILIN_XF) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o SPEC `ci:idx`)
   (CONJUNCTS_THEN2 (K ALL_TAC) ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
                  BEAL_PROF_SHAPE_XGROUP] THEN
  ASM_SMT_TAC[BEAL_PROF_SHAPE_CODE_VEC; BEAL_PROF_SHAPE_BILIN_SCALE_R]]);;

type_invention_error := false;;
