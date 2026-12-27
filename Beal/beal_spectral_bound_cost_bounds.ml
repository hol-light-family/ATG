(* ========================================================================= *)
(* Real-valued cost increments, for adding up deterministic bounds: a        *)
(* reading R is affordable over a reading B at the price d                   *)
(* (beal_sb_afford L A R B d) when beal_pc_read_ub L A R B (\i. d); the      *)
(* rules BEAL_SB_AFFORD_MONO, _WEAKEN, _TRANS, _ATTACH, the rules for sums   *)
(* of readings (_SUM, _MANY, _ONE), for a larger base reading (_OVER) and    *)
(* for a reading below a sup over two finite index sets (_ROWS), for probe   *)
(* readings (_READ, _BASE) and for windows (_WIN).                           *)
(*                                                                           *)
(* Encoding (the public constants beal_pc_... of the probe calculus).        *)
(* - L:beal_series, A:I->beal_env; a reading is a normalized predicate R     *)
(*   with beal_pc_read L A R; the constant price d is the family \i. d;      *)
(*   R <= S is beal_pc_read_le R S, R sup S is beal_pc_read_sup R S, bot is  *)
(*   beal_pc_read_bot L A; the sup of the readings f j over a finite set J   *)
(*   of any type Y is beal_pc_read_fsup L A J f (the form of                 *)
(*   BEAL_PC_READ_UB_FINSET_SUP), the number of its elements is CARD J and   *)
(*   the sum over J is sum J c.                                              *)
(* - BEAL_SB_AFFORD_READ, _BASE: Y:I->(idx)group is the family of the        *)
(*   groups of the probes P, Q (beal_pc_probe L si Y P), g:I->idx->idx the   *)
(*   family of maps, with its typing on the carriers and eventually typed    *)
(*   as in BEAL_PC_PROBE_READ_UB; the tap and the cap are at the site        *)
(*   vec 0. That the cap equals the constant d is stated with beal_asym_eq.  *)
(* - BEAL_SB_AFFORD_WIN: Z:beal_sm with beal_sm_scaled_model k v kappa Z     *)
(*   and the window laws as the hypothesis beal_sm_window_laws k v kappa Z;  *)
(*   the window is w with beal_wp_win k A w; the readings are on the         *)
(*   constant family \z. A; the profile g comes with                         *)
(*   beal_prof_window (&0) g; its integral is                                *)
(*   beal_meas_integral_on beal_prof_log_haar (:real) g (0 if g is not       *)
(*   integrable).                                                            *)
(* - The typing hypotheses are explicit (beal_pc_series L, beal_pc_read,     *)
(*   beal_pc_probe, beal_pc_envs A, the typing of g), in each statement      *)
(*   exactly as far as its proof needs them: BEAL_SB_AFFORD_WEAKEN and       *)
(*   _TRANS hold for all arguments.                                          *)
(* - BEAL_SB_AFFORD_SUM, _MANY, _ONE: the readings f j are asked for j IN J  *)
(*   only.                                                                   *)
(* Inputs: Beal/beal_window_price_standard.ml (through it the window         *)
(* readings of Beal/beal_window_price_read.ml, the public laws of the        *)
(* probe calculus and the profile laws of Beal/beal_profile_laws.ml).        *)
(* Proofs. The rules up to BEAL_SB_AFFORD_BASE are proved from               *)
(* BEAL_PC_READ_UB_MONO, _WEAKEN, _TRANS, _SUP_RIGHT, _FINSET_SUP,           *)
(* BEAL_PC_PROBE_READ_UB, BEAL_PC_WORLD_SEES_READ,                           *)
(* BEAL_PC_PROBE_READ_UB_BOT, BEAL_PC_PROBE_DEFECT_TAP_RIGHT.                *)
(* BEAL_SB_AFFORD_WIN: BEAL_SB_AFFORD_READ at                                *)
(* Q = beal_sm_view Z cut Beal_shape_id (&0) g with BEAL_WP_WIN_GLOB_TYPED,  *)
(* BEAL_SM_REALIZES_PROFILE_HAS; the defect by BEAL_PC_PROBE_DEFECT_OF_GE    *)
(* with BEAL_SM_VIEW_MONO, BEAL_BAND_WINDOW_UP; the caps by                  *)
(* BEAL_SM_VIEW_CAP_UP, BEAL_SM_VIEW_CAP_ZERO, BEAL_PROF_SHAPE_CARD_ID;      *)
(* BEAL_BAND_LID_ZERO for the window reading; the arithmetic of the five     *)
(* asymptotic relations by BEAL_ASYM_ARITH_TAC.                              *)
(* Arithmetic priority: real. No natural-number binder.                      *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_window_price_standard.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Real-valued cost increments: a reading R is affordable over a reading B   *)
(* at the real price d.                                                      *)
(* ------------------------------------------------------------------------- *)

let beal_sb_afford = new_definition
 `beal_sb_afford (L:beal_series) (A:I->beal_env) (R:beal_probe)
                 (B:beal_probe) (d:real) <=>
    beal_pc_read_ub L A R B (\i. d)`;;

let BEAL_SB_AFFORD_MONO = prove
 (`!(L:beal_series) A R R' B B' d.
        beal_pc_series L /\
        beal_pc_read L A R /\ beal_pc_read L A B /\
        beal_pc_read L A R' /\ beal_pc_read L A B' /\
        beal_sb_afford L A R B d /\
        beal_pc_read_le R' R /\ beal_pc_read_le B B'
        ==> beal_sb_afford L A R' B' d`,
  ASM_SMT_TAC[beal_sb_afford; BEAL_PC_READ_UB_MONO]);;

(* Holds for every net: no hypothesis on L *)
let BEAL_SB_AFFORD_WEAKEN = prove
 (`!(L:beal_series) A R B d d'.
        beal_sb_afford L A R B d /\ d <= d'
        ==> beal_sb_afford L A R B d'`,
  REWRITE_TAC[beal_sb_afford] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BEAL_PC_READ_UB_WEAKEN THEN EXISTS_TAC `\i:I. (d:real)` THEN
  ASM_REWRITE_TAC[beal_asym_le] THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(\i:I. d <= d' + e) = (\i. T)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[EVENTUALLY_TRUE]]);;

let BEAL_SB_AFFORD_TRANS = prove
 (`!(L:beal_series) A R B B' d d'.
        beal_sb_afford L A R B d /\ beal_sb_afford L A B B' d'
        ==> beal_sb_afford L A R B' (d + d')`,
  ASM_SMT_TAC[beal_sb_afford; BEAL_PC_READ_UB_TRANS]);;

let BEAL_SB_AFFORD_ATTACH = prove
 (`!(L:beal_series) A R B d.
        beal_pc_series L /\ beal_pc_read L A R /\ beal_pc_read L A B /\
        beal_sb_afford L A R B d
        ==> beal_sb_afford L A (beal_pc_read_sup R B) B d`,
  ASM_SMT_TAC[beal_sb_afford; BEAL_PC_READ_UB_SUP_RIGHT;
    BEAL_PC_READ_SUP_IDEM]);;

(* J is a finite set of any type *)
let BEAL_SB_AFFORD_SUM = prove
 (`!(L:beal_series) A (J:Y->bool) f B c.
        beal_pc_series L /\ FINITE J /\ beal_pc_read L A B /\
        (!j. j IN J ==> beal_pc_read L A (f j)) /\
        (!j. j IN J ==> beal_sb_afford L A (f j) B (c j))
        ==> beal_sb_afford L A (beal_pc_read_fsup L A J f) B (sum J c)`,
  REWRITE_TAC[beal_sb_afford] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PC_READ_ENVS) THEN
  MATCH_MP_TAC BEAL_PC_READ_UB_MONO THEN
  MAP_EVERY EXISTS_TAC
   [`beal_pc_read_fsup (L:beal_series) A (J:Y->bool) f`;
    `beal_pc_read_fsup (L:beal_series) A (J:Y->bool) (\j. (B:beal_probe))`] THEN
  ASM_SIMP_TAC[BEAL_PC_READ_LE_REFL; BEAL_PC_READ_FSUP] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`L:beal_series`; `A:I->beal_env`; `J:Y->bool`;
                   `f:Y->beal_probe`; `\j:Y. (B:beal_probe)`;
                   `\(j:Y) (i:I). (c:Y->real) j`]
      BEAL_PC_READ_UB_FINSET_SUP) THEN
    ASM_SIMP_TAC[];
    REWRITE_TAC[beal_pc_read_le; beal_pc_read_fsup; beal_pc_read_bot] THEN
    ASM_SMT_TAC[BEAL_PC_READ_NORMAL]]);;

let BEAL_SB_AFFORD_MANY = prove
 (`!(L:beal_series) A (J:Y->bool) f B d.
        beal_pc_series L /\ FINITE J /\ beal_pc_read L A B /\
        (!j. j IN J ==> beal_pc_read L A (f j)) /\
        (!j. j IN J ==> beal_sb_afford L A (f j) B d)
        ==> beal_sb_afford L A (beal_pc_read_fsup L A J f) B (&(CARD J) * d)`,
  ASM_SMT_TAC[BEAL_SB_AFFORD_SUM; SUM_CONST]);;

(* A saving on one read among many *)
let BEAL_SB_AFFORD_ONE = prove
 (`!(L:beal_series) A (J:Y->bool) f B d a.
        beal_pc_series L /\ FINITE J /\ beal_pc_read L A B /\
        (!j. j IN J ==> beal_pc_read L A (f j)) /\
        (!j. j IN J ==> beal_sb_afford L A (f j) B d) /\
        (?j. j IN J /\ beal_sb_afford L A (f j) B (d - a))
        ==> beal_sb_afford L A (beal_pc_read_fsup L A J f) B
                           (&(CARD J) * d - a)`,
  ASM_SMT_TAC[BEAL_SB_AFFORD_SUM; SUM_SUB; SUM_CONST; SUM_DELTA]);;

(* A reading affordable over B is affordable over a reading above B *)
let BEAL_SB_AFFORD_OVER = prove
 (`!(L:beal_series) A R B B' d.
        beal_sb_afford L A R B d /\
        beal_pc_series L /\ beal_pc_read L A R /\ beal_pc_read L A B /\
        beal_pc_read L A B' /\ beal_pc_read_le B B'
        ==> beal_sb_afford L A R B' d`,
  MESON_TAC[BEAL_SB_AFFORD_MONO; BEAL_PC_READ_LE_REFL]);;
(* A reading below the sup, over two finite index sets, of readings that     *)
(* are affordable over B, attached to B, is affordable over B at the sum of  *)
(* the prices (BEAL_SB_AFFORD_MONO, _ATTACH, _SUM twice)                     *)
let BEAL_SB_AFFORD_ROWS = prove
 (`!(L:beal_series) A (J:Y->bool) (K:X->bool) f B c R.
        beal_pc_read_le R
          (beal_pc_read_sup
             (beal_pc_read_fsup L A J (\j. beal_pc_read_fsup L A K (f j))) B) /\
        beal_pc_series L /\ beal_pc_envs A /\ FINITE J /\ FINITE K /\
        beal_pc_read L A B /\ beal_pc_read L A R /\
        (!j n. j IN J /\ n IN K
               ==> beal_pc_read L A (f j n) /\
                   beal_sb_afford L A (f j n) B (c j n))
        ==> beal_sb_afford L A R B (sum J (\j. sum K (c j)))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BEAL_SB_AFFORD_MONO THEN
  ASM_SMT_TAC[BEAL_PC_READ_LE_REFL; BEAL_PC_READ_SUP; BEAL_PC_READ_FSUP;
    BEAL_SB_AFFORD_ATTACH; BEAL_SB_AFFORD_SUM]);;
(* Paying probe defect over an already supplied probe *)
let BEAL_SB_AFFORD_READ = prove
 (`!(L:beal_series) A (Y:I->(idx)group) si g P Q B d.
        beal_pc_series L /\ beal_pc_read L A B /\
        beal_pc_probe L si Y P /\ beal_pc_probe L si Y Q /\
        (!i c. c IN beal_cone_env_carrier (A i)
               ==> g i c IN group_carrier (Y i)) /\
        eventually (\i. beal_cone_env_typed (A i) si (g i)) (FST L) /\
        beal_asym_le (FST L) (beal_pc_probe_defect L si Y P Q) (\i. d) /\
        (!W x. beal_pc_world_sees W B x
               ==> beal_pc_world_has W Q (\i w. g i (x i w)))
        ==> beal_sb_afford L A (beal_pc_probe_read L si Y A P g) B d`,
  REWRITE_TAC[beal_sb_afford] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PC_READ_ENVS) THEN
  MATCH_MP_TAC BEAL_PC_READ_UB_WEAKEN THEN
  EXISTS_TAC `beal_pc_probe_defect (L:beal_series) si Y P Q` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC BEAL_PC_READ_UB_MONO THEN
  MAP_EVERY EXISTS_TAC
   [`beal_pc_probe_read (L:beal_series) si Y A P g`;
    `beal_pc_probe_read (L:beal_series) si Y A Q g`] THEN
  ASM_SMT_TAC[BEAL_PC_PROBE_READ; BEAL_PC_PROBE_READ_UB;
    BEAL_PC_READ_LE_IFF; BEAL_PC_READ_NORMAL; beal_pc_world_sees;
    BEAL_PC_WORLD_SEES_READ]);;

let BEAL_SB_AFFORD_BASE = prove
 (`!(L:beal_series) A (Y:I->(idx)group) si g P d.
        beal_pc_series L /\ beal_pc_envs A /\
        beal_pc_probe L si Y P /\
        (!i c. c IN beal_cone_env_carrier (A i)
               ==> g i c IN group_carrier (Y i)) /\
        eventually (\i. beal_cone_env_typed (A i) si (g i)) (FST L) /\
        beal_pc_probe_le (beal_pc_probe_tap L si Y (vec 0)) P /\
        beal_asym_eq (FST L) (beal_pc_probe_cap L si Y P (vec 0)) (\i. d)
        ==> beal_sb_afford L A (beal_pc_probe_read L si Y A P g)
                           (beal_pc_read_bot L A) d`,
  ASM_SMT_TAC[beal_sb_afford; BEAL_PC_PROBE_READ_UB_BOT; BEAL_PC_READ_UB_CONGR;
    BEAL_PC_PROBE_DEFECT_TAP_RIGHT]);;

(* Saving a profile's integral on a window *)
let BEAL_SB_AFFORD_WIN = prove
 (`!(k:K ring) v kappa (Z:beal_sm) A w D h B g.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        beal_wp_win k A w /\
        &0 <= h /\
        beal_pc_read (beal_sm_series Z) (\z. A) B /\
        beal_prof_window (&0) g /\
        (!r. &0 < r ==> g r <= beal_band_up D (&0) h r) /\
        (!W x. beal_pc_world_sees W B x
               ==> beal_sm_realizes_profile k Z W (beal_wp_win_cut w) g
                     (\z om. beal_wp_win_x w (x z om)))
        ==> beal_sb_afford (beal_sm_series Z) (\z. A)
              (beal_wp_win_read Z A w D h (&0)) B
              (beal_cone_sector_mass (beal_cut_j (beal_wp_win_cut w)) *
               (beal_band_len D * h -
                beal_meas_integral_on beal_prof_log_haar (:real) g))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_wp_win_read; BEAL_BAND_LID_ZERO] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  MATCH_MP_TAC BEAL_SB_AFFORD_READ THEN
  EXISTS_TAC
   `beal_sm_view (Z:beal_sm) (beal_wp_win_cut (w:beal_wp_win))
                 Beal_shape_id (&0) g` THEN
  ASM_REWRITE_TAC[BEAL_SM_SERIES_U] THEN
  SUBGOAL_THEN
   `beal_pc_groups (\z. ring_additive_group (beal_sm_r (Z:beal_sm) z))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_pc_groups; RING_ADDITIVE_GROUP;
     ABELIAN_RING_ADDITIVE_GROUP; BEAL_SM_R_FINITE];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_SM_VIEW_ID];
    ASM_SIMP_TAC[BEAL_SM_VIEW_ID];
    REPEAT STRIP_TAC THEN REWRITE_TAC[RING_ADDITIVE_GROUP] THEN
    FIRST_ASSUM(MP_TAC o ISPECL [`i:beal_sm_iota`] o MATCH_MP BEAL_SM_GLOB) THEN
    ASM_REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[beal_wp_win];
    ASM_SIMP_TAC[BEAL_WP_WIN_GLOB_TYPED];
    (* the defect of the lid over the profile: BEAL_PC_PROBE_DEFECT_OF_GE,   *)
    (* BEAL_SM_VIEW_MONO, BEAL_SM_VIEW_CAP_UP, BEAL_PC_PROBE_CAP_ZERO,       *)
    (* BEAL_SM_VIEW_CAP_ZERO, BEAL_PROF_SHAPE_CARD_ID                        *)
    MAP_EVERY (fun t -> MP_TAC(ISPECL
     [`beal_sm_series (Z:beal_sm)`;
      `beal_cut_i (beal_wp_win_cut (w:beal_wp_win))`;
      `\z:beal_sm_iota. ring_additive_group (beal_sm_r (Z:beal_sm) z)`;
      mk_comb(`beal_sm_view (Z:beal_sm)
                 (beal_wp_win_cut (w:beal_wp_win))
                 Beal_shape_id (&0)`,t)]
     BEAL_PC_PROBE_CAP_ZERO)) [`g:real->real`; `beal_band_up D (&0) h`] THEN
    MP_TAC(ISPECL
     [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`;
      `beal_wp_win_cut (w:beal_wp_win)`; `Beal_shape_id`;
      `g:real->real`] BEAL_SM_VIEW_CAP_ZERO) THEN
    MP_TAC(ISPECL
     [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`;
      `beal_wp_win_cut (w:beal_wp_win)`; `&0`; `h:real`;
      `D:beal_band`] BEAL_SM_VIEW_CAP_UP) THEN
    MP_TAC(ISPECL
     [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`;
      `beal_wp_win_cut (w:beal_wp_win)`; `Beal_shape_id`; `&0`;
      `g:real->real`; `beal_band_up D (&0) h`] BEAL_SM_VIEW_MONO) THEN
    ASM_SIMP_TAC[BEAL_PROF_WINDOW_TO_RADIAL; BEAL_BAND_WINDOW_UP] THEN
    DISCH_THEN(MP_TAC o MATCH_MP (ISPECL
     [`beal_sm_series (Z:beal_sm)`;
      `beal_cut_i (beal_wp_win_cut (w:beal_wp_win))`;
      `\z:beal_sm_iota. ring_additive_group (beal_sm_r (Z:beal_sm) z)`]
     BEAL_PC_PROBE_DEFECT_OF_GE)) THEN
    ASM_SIMP_TAC[BEAL_SM_SERIES_U; BEAL_CONE_UP_ZERO; BEAL_PROF_SHAPE_ID_X;
                 BEAL_PROF_SHAPE_CARD_ID; REAL_MUL_LID;
                 REAL_ARITH `&0 <= h ==> max (&0) h - &0 = h`] THEN
    ABBREV_TAC
     `Y = \z:beal_sm_iota. ring_additive_group (beal_sm_r (Z:beal_sm) z)` THEN
    ABBREV_TAC
     `P = beal_sm_view (Z:beal_sm)
            (beal_wp_win_cut (w:beal_wp_win))
            Beal_shape_id (&0) (beal_band_up D (&0) h)` THEN
    ABBREV_TAC
     `Q = beal_sm_view (Z:beal_sm)
            (beal_wp_win_cut (w:beal_wp_win))
            Beal_shape_id (&0) g` THEN
    DISCH_THEN(fun t1 -> DISCH_THEN(fun t2 -> DISCH_THEN(fun t3 ->
     DISCH_THEN(fun t4 -> DISCH_THEN(fun t5 ->
       BEAL_ASYM_ARITH_TAC[t1; t2; t3; t4; t5])))));
    ASM_SMT_TAC[BEAL_SM_REALIZES_PROFILE_HAS]]);;

type_invention_error := false;;
