(* ========================================================================= *)
(* The interpolation rule of the layers of a local model. If a radial        *)
(* profile h lies under the pointwise combination (1 - t) f + t g of two     *)
(* radial profiles, then the readings of the three layers interpolate: the   *)
(* price of reading the layer of h is jointly convex in the prices of the    *)
(* two others.                                                               *)
(*                                                                           *)
(*   BEAL_LM_INTERP_LAYER       the interpolation rule                       *)
(*                                                                           *)
(* Encoding (as Beal/beal_profile_raster_laws.ml; the reading as in the      *)
(* conjunct BEAL_SM_WINDOW_LAWS_INTERP_VIEW of beal_sm_window_laws in        *)
(* Beal/beal_profile_rules.ml, which is proved from this statement in        *)
(* Beal/beal_profile_zoom_apply.ml: BEAL_SM_ZOOMING_INTERP_VIEW).            *)
(* - A local model is Lm:beal_lm with beal_lm_local_model p Lm; a cut is     *)
(*   D:beal_cut; the layer is beal_lm_layer Lm D S a f, a screen on          *)
(*   beal_cut_i D with the family of groups                                  *)
(*   (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)).                        *)
(* - The environments are A:(B)beal_lm_iota->beal_env with beal_pc_envs A;   *)
(*   the map into the shape is x:(B)beal_lm_iota->idx->idx, typed at EVERY   *)
(*   index on the carriers (the map of a reading); that x is eventually      *)
(*   typed at the sector of the cut is eventually                            *)
(*   (\i. beal_cone_env_typed (A i) (beal_cut_i D) (x i)) beal_lm_u.         *)
(* - The reading of a screen P is beal_pc_probe_read (beal_lm_series Lm)     *)
(*   (beal_cut_i D) (family) A P x; the interpolation of readings is         *)
(*   beal_pc_read_interp (beal_lm_series Lm) A t R0 R1 Rm.                   *)
(* - The floors a, b, m and the weight t are real numbers; there is NO       *)
(*   hypothesis 0 <= t <= 1 (beal_pc_read_interp is defined for every real   *)
(*   t; the conjunct BEAL_SM_WINDOW_LAWS_INTERP_VIEW has the hypothesis,     *)
(*   BEAL_SM_ZOOMING_INTERP_VIEW and this theorem have not).                 *)
(* The Bose laws are no hypothesis of the statement (it has the typing       *)
(* only): the file has the needs line of Beal/beal_bose_existence.ml.        *)
(* Proof. With p(P) := the interpolation at t of the readings of the layers  *)
(* of f, g and of the screen P: p is closed under sup of screens             *)
(* (BEAL_PC_PROBE_READ_SUP, BEAL_PC_READ_INTERP_SUP); two balanced shifts    *)
(* of a layer fit under the endpoints (BEAL_PC_READ_INTERP_READ_SHIFT at     *)
(* 0 = (1 - t) up(-(t d)) + t up(-((t - 1) d)), BEAL_LM_LAYER_SHIFT,         *)
(* BEAL_PC_READ_INTERP_MONO with BEAL_PC_PROBE_READ_MONO and                 *)
(* BEAL_LM_LAYER_MONO); hence the tap (BEAL_LM_LAYER_CONST) and, for every   *)
(* d, the layer of j' d = max m (min h (min (f + t d) (g + (t - 1) d)))      *)
(* (BEAL_LM_LAYER_RAISE, BEAL_PROF_RADIAL_INF2, _SHIFT, _RAISE); the         *)
(* rational d cover h (for 0 < r and m < y < h r a rational d near           *)
(* g r - f r has y < j' d r: RATIONAL_APPROXIMATION and a linear estimate);  *)
(* then BEAL_LM_G_APPROX_OF_COUNTABLE                                        *)
(* (Beal/beal_profile_raster_density.ml) at the measure                      *)
(* beal_lm_mu_shape Lm (beal_cut_j D) S (&1) with BEAL_LM_LAYER_SUP gives    *)
(* for every e > 0 a profile j with p (layer j) and cost h j <= e, and       *)
(* BEAL_PC_READ_INTERP_OF_APPROX concludes with BEAL_PC_READ_UB_REFL,        *)
(* BEAL_PC_READ_UB_WEAKEN, BEAL_PC_PROBE_READ_UB and BEAL_LM_LAYER_DEFECT.   *)
(* Lemmas: BEAL_LM_INTERP_LAYER_SUP (the closure under sup, for any          *)
(* series), BEAL_LM_INTERP_LAYER_FIT (the two balanced shifts),              *)
(* BEAL_LM_INTERP_LAYER_APPROX (the tap, the profiles under the endpoints,   *)
(* the cover and the use of BEAL_LM_G_APPROX_OF_COUNTABLE, for a property q  *)
(* of screens that is closed under sup and holds for the layers that fit).   *)
(* Inputs: Beal/beal_profile_raster_laws.ml (beal_lm_layer and the layer     *)
(* lemmas; through it the raster chain, Beal/beal_cut.ml and the public      *)
(* laws of the probe calculus). Uses the Bose laws.                          *)
(* Arithmetic priority: real. No natural number variable occurs.             *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_profile_raster_laws.ml";;
needs "Beal/beal_bose_existence.ml";;        (* the Bose laws *)
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Interpolation of layers.                                                  *)
(* ------------------------------------------------------------------------- *)

(* closure of the interpolation of a read under sup of probes *)
let BEAL_LM_INTERP_LAYER_SUP = prove
 (`!(L:beal_series) si Y A (x:I->idx->idx) t R0 R1 P Q.
        beal_pc_series L /\ beal_pc_envs A /\
        beal_pc_probe L si Y P /\ beal_pc_probe L si Y Q /\
        (!i c. c IN beal_cone_env_carrier (A i)
               ==> x i c IN group_carrier (Y i)) /\
        eventually (\i. beal_cone_env_typed (A i) si (x i)) (FST L) /\
        beal_pc_read L A R0 /\ beal_pc_read L A R1 /\
        beal_pc_read_interp L A t R0 R1 (beal_pc_probe_read L si Y A P x) /\
        beal_pc_read_interp L A t R0 R1 (beal_pc_probe_read L si Y A Q x)
        ==> beal_pc_read_interp L A t R0 R1
              (beal_pc_probe_read L si Y A (beal_pc_probe_sup P Q) x)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_PC_PROBE_READ_SUP] THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `A:I->beal_env`; `t:real`; `R0:beal_probe`;
    `R1:beal_probe`;
    `beal_pc_probe_read (L:beal_series) si Y A P (x:I->idx->idx)`;
    `R0:beal_probe`; `R1:beal_probe`;
    `beal_pc_probe_read (L:beal_series) si Y A Q (x:I->idx->idx)`]
   BEAL_PC_READ_INTERP_SUP) THEN
  ASM_SIMP_TAC[BEAL_PC_READ_SUP_IDEM; BEAL_PC_PROBE_READ]);;

let BEAL_LM_INTERP_LAYER_FIT_MONO = prove
 (`!(L:beal_series) A t R0 R1 Rm S0 S1 Sm.
      beal_pc_read_interp L A t R0 R1 Rm
      ==> beal_pc_series L /\
          beal_pc_read L A R0 /\ beal_pc_read L A R1 /\
          beal_pc_read L A Rm /\ beal_pc_read L A S0 /\
          beal_pc_read L A S1 /\ beal_pc_read L A Sm /\
          beal_pc_read_le R0 S0 /\ beal_pc_read_le R1 S1 /\
          beal_pc_read_le Sm Rm
          ==> beal_pc_read_interp L A t S0 S1 Sm`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_PC_READ_INTERP_MONO]);;

(* the typing facts of a reading of layers along a typed map, in the forms   *)
(* in which the laws of readings ask for them                                *)
let BEAL_LM_INTERP_LAYER_TYPING = prove
 (`!p (Lm:beal_lm) (D:beal_cut) S A x.
        beal_lm_local_model p Lm /\
        beal_pc_envs A /\
        (!i y. y IN beal_cone_env_carrier (A i)
               ==> x i y IN beal_prof_shape_x S (beal_lm_r Lm i)) /\
        eventually (\i. beal_cone_env_typed (A i) (beal_cut_i D) (x i))
                   beal_lm_u
        ==> beal_pc_series (beal_lm_series Lm) /\
            (!i c. c IN beal_cone_env_carrier (A i)
                   ==> x i c IN
                       group_carrier
                        ((\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) i)) /\
            eventually (\i. beal_cone_env_typed (A i) (beal_cut_i D) (x i))
                       (FST (beal_lm_series Lm)) /\
            (!n j. beal_pc_probe (beal_lm_series Lm) (beal_cut_i D)
                     (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                     (beal_lm_layer Lm D S n j)) /\
            (!P. beal_pc_probe (beal_lm_series Lm) (beal_cut_i D)
                   (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) P
                 ==> beal_pc_read (beal_lm_series Lm) A
                       (beal_pc_probe_read (beal_lm_series Lm) (beal_cut_i D)
                          (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) A P
                          x))`,
  ASM_SMT_TAC[BEAL_PROF_SHAPE_XGROUP; BEAL_LM_SERIES_CLAUSES; BEAL_LM_SERIES;
    beal_lm_screen; BEAL_LM_LAYER; BEAL_PC_PROBE_READ]);;

(* two balanced shifts of a layer fit under the endpoints *)
let BEAL_LM_INTERP_LAYER_FIT = prove
 (`!p (Lm:beal_lm) (D:beal_cut) S a b f g t A x n j d.
        beal_lm_local_model p Lm /\
        beal_prof_radial a f /\
        beal_prof_radial b g /\
        beal_prof_radial n j /\
        beal_pc_envs A /\
        (!i y. y IN beal_cone_env_carrier (A i)
               ==> x i y IN beal_prof_shape_x S (beal_lm_r Lm i)) /\
        eventually (\i. beal_cone_env_typed (A i) (beal_cut_i D) (x i))
                   beal_lm_u /\
        (!r. &0 < r ==> j r <= f r + t * d) /\
        (!r. &0 < r ==> j r <= g r + (t - &1) * d)
        ==> beal_pc_read_interp (beal_lm_series Lm) A t
              (beal_pc_probe_read (beal_lm_series Lm) (beal_cut_i D)
                 (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) A
                 (beal_lm_layer Lm D S a f) x)
              (beal_pc_probe_read (beal_lm_series Lm) (beal_cut_i D)
                 (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) A
                 (beal_lm_layer Lm D S b g) x)
              (beal_pc_probe_read (beal_lm_series Lm) (beal_cut_i D)
                 (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) A
                 (beal_lm_layer Lm D S n j) x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_LM_INTERP_LAYER_TYPING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`beal_lm_series (Lm:beal_lm)`; `A:(B)beal_lm_iota->beal_env`;
    `beal_cut_i D`;
    `\i. beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) i)`;
    `beal_lm_layer (Lm:beal_lm) D S n j`; `t:real`;
    `beal_cone_up (--(t * d))`; `beal_cone_up (--((t - &1) * d))`;
    `vec 0:real^2`; `x:(B)beal_lm_iota->idx->idx`]
   BEAL_PC_READ_INTERP_READ_SHIFT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[beal_cone_up; CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VEC_COMPONENT;
      VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_PC_PROBE_SHIFT_ZERO] THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `D:beal_cut`; `S:beal_shape`; `n:real`;
    `j:real->real`; `--(t * d)`] BEAL_LM_LAYER_SHIFT) THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `D:beal_cut`; `S:beal_shape`; `n:real`;
    `j:real->real`; `--((t - &1) * d)`] BEAL_LM_LAYER_SHIFT) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP BEAL_LM_INTERP_LAYER_FIT_MONO) THEN
  ASM_SIMP_TAC[BEAL_PC_READ_LE_REFL] THEN CONJ_TAC THEN
  MATCH_MP_TAC BEAL_PC_PROBE_READ_MONO THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC BEAL_LM_LAYER_MONO THEN EXISTS_TAC `p:num` THEN
  ASM_SIMP_TAC[BEAL_PROF_RADIAL_SHIFT] THEN
  ASM_SMT_TAC[]);;

(* the analysis: a property of screens that is closed under sup and holds   *)
(* for the layers that fit under the endpoints holds for layers that        *)
(* approximate h                                                            *)
let BEAL_LM_INTERP_LAYER_APPROX = prove
 (`!p (Lm:beal_lm) (D:beal_cut) S a b m f g h t (q:beal_lm_screen->bool).
        beal_lm_local_model p Lm /\
        beal_prof_radial a f /\
        beal_prof_radial b g /\
        beal_prof_radial m h /\
        (!r. &0 < r ==> h r <= (&1 - t) * f r + t * g r) /\
        (!P R. beal_lm_screen Lm (beal_cut_i D) S P /\
               beal_lm_screen Lm (beal_cut_i D) S R /\ q P /\ q R
               ==> q (beal_pc_probe_sup P R)) /\
        (!n j d. beal_prof_radial n j /\
                 (!r. &0 < r ==> j r <= f r + t * d) /\
                 (!r. &0 < r ==> j r <= g r + (t - &1) * d)
                 ==> q (beal_lm_layer Lm D S n j))
        ==> !e. &0 < e
                ==> ?j. beal_prof_radial m j /\
                        q (beal_lm_layer Lm D S m j) /\
                        beal_lm_g_cost
                          (beal_lm_mu_shape Lm (beal_cut_j D) S (&1)) h j <= e`,
  REPEAT GEN_TAC THEN INTRO_TAC "lm ra rb rm hle psup fit" THEN
  SUBGOAL_THEN
   `!n j. beal_lm_screen (Lm:beal_lm) (beal_cut_i D) S
            (beal_lm_layer Lm D S n j)`
  ASSUME_TAC THENL [ASM_SMT_TAC[BEAL_LM_LAYER]; ALL_TAC] THEN
  (* the tap *)
  SUBGOAL_THEN
   `(q:beal_lm_screen->bool) (beal_lm_layer (Lm:beal_lm) D S m (\r. m))`
  ASSUME_TAC THENL
   [USE_THEN "fit" MATCH_MP_TAC THEN EXISTS_TAC `b - a` THEN
    REWRITE_TAC[BEAL_PROF_RADIAL_CONST] THEN
    MP_TAC(SPEC_ALL BEAL_PROF_RADIAL_NEAR) THEN
    MP_TAC(ISPECL [`b:real`; `g:real->real`] BEAL_PROF_RADIAL_NEAR) THEN
    MP_TAC(ISPECL [`m:real`; `h:real->real`] BEAL_PROF_RADIAL_NEAR) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `l3:real` STRIP_ASSUME_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `l2:real` STRIP_ASSUME_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `l1:real` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `m <= (&1 - t) * a + t * b` ASSUME_TAC THENL
     [SUBGOAL_THEN
       `?r0. &0 < r0 /\ r0 < l1 /\ r0 < l2 /\ r0 < l3`
      STRIP_ASSUME_TAC THENL
       [EXISTS_TAC `min l1 (min l2 l3) / &2` THEN ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THEN X_GEN_TAC `r:real` THEN DISCH_TAC THENL
     [MP_TAC(SPEC_ALL BEAL_PROF_RADIAL_LE);
      MP_TAC(ISPECL [`b:real`; `g:real->real`; `r:real`]
        BEAL_PROF_RADIAL_LE)] THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  (* the profiles under the endpoints *)
  SUBGOAL_THEN
   `!d. beal_prof_radial (min m (min (a + t * d) (b + (t - &1) * d)))
          (\r. min (h r) (min (f r + t * d) (g r + (t - &1) * d)))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_PROF_RADIAL_INF2; BEAL_PROF_RADIAL_SHIFT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d. beal_prof_radial m
          (\r. max m (min (h r) (min (f r + t * d) (g r + (t - &1) * d)))) /\
        (q:beal_lm_screen->bool)
          (beal_lm_layer (Lm:beal_lm) D S m
            (\r. max m (min (h r) (min (f r + t * d) (g r + (t - &1) * d)))))`
  ASSUME_TAC THENL
   [X_GEN_TAC `d:real` THEN
    MP_TAC(ISPECL
     [`min m (min (a + t * d) (b + (t - &1) * d))`; `m:real`;
      `\r:real. min (h r) (min (f r + t * d) (g r + (t - &1) * d))`]
     BEAL_PROF_RADIAL_RAISE) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL [REAL_ARITH_TAC; DISCH_TAC] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`p:num`; `Lm:beal_lm`; `D:beal_cut`; `S:beal_shape`;
      `min m (min (a + t * d) (b + (t - &1) * d))`; `m:real`;
      `\r:real. min (h r) (min (f r + t * d) (g r + (t - &1) * d))`]
     BEAL_LM_LAYER_RAISE) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL [REAL_ARITH_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_SIMP_TAC[GSYM BEAL_LM_LAYER_CONST] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  (* the rational shifts cover h *)
  SUBGOAL_THEN
   `!r y. &0 < r /\ m < y /\ y < h r
          ==> ?d. d IN rational /\
                  y <= max m (min (h r)
                                  (min (f r + t * d) (g r + (t - &1) * d)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`(g:real->real) r - f r`;
      `((h:real->real) r - y) / (abs t + abs(t - &1) + &1)`] RATIONAL_APPROXIMATION) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d:real` THEN
    REWRITE_TAC[IN] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `abs(t * (d - ((g:real->real) r - f r))) < (h:real->real) r - y /\
      abs((t - &1) * (d - (g r - f r))) < h r - y`
    MP_TAC THENL
     [ASM_SMT_TAC[REAL_ABS_MUL; REAL_LT_RDIV_EQ];
      ALL_TAC] THEN
    USE_THEN "hle" (MP_TAC o SPEC `r:real`) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`beal_lm_mu_shape (Lm:beal_lm) (beal_cut_j D) S (&1)`; `m:real`;
    `h:real->real`;
    `\j. (q:beal_lm_screen->bool) (beal_lm_layer (Lm:beal_lm) D S m j)`;
    `rational`;
    `\d r. max m (min ((h:real->real) r)
                      (min (f r + t * d) (g r + (t - &1) * d)))`;
    `e:real`] BEAL_LM_G_APPROX_OF_COUNTABLE) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[COUNTABLE_RATIONAL] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_LM_G_SPECTRUM_MU_SHAPE];
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `D:beal_cut`; `S:beal_shape`;
                   `m:real`; `g':real->real`; `h':real->real`]
      BEAL_LM_LAYER_SUP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "psup" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN] THEN EXISTS_TAC `&0` THEN
    REWRITE_TAC[RATIONAL_CLOSED]]);;

let BEAL_LM_INTERP_LAYER = prove
 (`!p (Lm:beal_lm) (D:beal_cut) S a b m f g h t A x.
        beal_lm_local_model p Lm /\
        beal_prof_radial a f /\
        beal_prof_radial b g /\
        beal_prof_radial m h /\
        (!r. &0 < r ==> h r <= (&1 - t) * f r + t * g r) /\
        beal_pc_envs A /\
        (!i y. y IN beal_cone_env_carrier (A i)
               ==> x i y IN beal_prof_shape_x S (beal_lm_r Lm i)) /\
        eventually (\i. beal_cone_env_typed (A i) (beal_cut_i D) (x i))
                   beal_lm_u
        ==> beal_pc_read_interp (beal_lm_series Lm) A t
              (beal_pc_probe_read (beal_lm_series Lm) (beal_cut_i D)
                 (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) A
                 (beal_lm_layer Lm D S a f) x)
              (beal_pc_probe_read (beal_lm_series Lm) (beal_cut_i D)
                 (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) A
                 (beal_lm_layer Lm D S b g) x)
              (beal_pc_probe_read (beal_lm_series Lm) (beal_cut_i D)
                 (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) A
                 (beal_lm_layer Lm D S m h) x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_LM_INTERP_LAYER_TYPING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC BEAL_PC_READ_INTERP_OF_APPROX THEN ASM_SIMP_TAC[] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `D:beal_cut`; `S:beal_shape`; `a:real`; `b:real`;
    `m:real`; `f:real->real`; `g:real->real`; `h:real->real`; `t:real`;
    `\P. beal_pc_read_interp (beal_lm_series (Lm:beal_lm)) A t
              (beal_pc_probe_read (beal_lm_series Lm) (beal_cut_i D)
                 (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) A
                 (beal_lm_layer Lm D S a f) x)
              (beal_pc_probe_read (beal_lm_series Lm) (beal_cut_i D)
                 (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) A
                 (beal_lm_layer Lm D S b g) x)
              (beal_pc_probe_read (beal_lm_series Lm) (beal_cut_i D)
                 (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) A
                 P (x:(B)beal_lm_iota->idx->idx))`]
   BEAL_LM_INTERP_LAYER_APPROX) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[beal_lm_screen; BEAL_LM_INTERP_LAYER_SUP];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_LM_INTERP_LAYER_FIT THEN
      MAP_EVERY EXISTS_TAC [`p:num`; `d:real`] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:real->real` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cost")))) THEN
  MAP_EVERY EXISTS_TAC
   [`beal_pc_probe_read (beal_lm_series (Lm:beal_lm)) (beal_cut_i D)
       (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) A
       (beal_lm_layer Lm D S a f) (x:(B)beal_lm_iota->idx->idx)`;
    `beal_pc_probe_read (beal_lm_series (Lm:beal_lm)) (beal_cut_i D)
       (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) A
       (beal_lm_layer Lm D S b g) (x:(B)beal_lm_iota->idx->idx)`;
    `beal_pc_probe_read (beal_lm_series (Lm:beal_lm)) (beal_cut_i D)
       (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) A
       (beal_lm_layer Lm D S m j) (x:(B)beal_lm_iota->idx->idx)`] THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `beal_asym_le (FST (beal_lm_series (Lm:beal_lm)))
                 (\i:(B)beal_lm_iota. &0) (\i. e)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_asym_le; ALWAYS_EVENTUALLY];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC BEAL_PC_READ_UB_WEAKEN THENL
   [EXISTS_TAC `\i:(B)beal_lm_iota. &0` THEN
    ASM_REWRITE_TAC[BEAL_PC_READ_UB_REFL];
    EXISTS_TAC `\i:(B)beal_lm_iota. &0` THEN
    ASM_REWRITE_TAC[BEAL_PC_READ_UB_REFL];
    EXISTS_TAC
     `beal_pc_probe_defect (beal_lm_series (Lm:beal_lm)) (beal_cut_i D)
        (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
        (beal_lm_layer Lm D S m h) (beal_lm_layer Lm D S m j)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC BEAL_PC_PROBE_READ_UB THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`p:num`; `Lm:beal_lm`; `D:beal_cut`; `S:beal_shape`; `m:real`;
      `h:real->real`; `j:real->real`] BEAL_LM_LAYER_DEFECT) THEN
    ASM_REWRITE_TAC[BEAL_LM_SERIES_CLAUSES] THEN
    DISCH_THEN(fun th ->
      USE_THEN "cost" (fun c -> BEAL_ASYM_LINARITH_TAC[th; c]))]);;

type_invention_error := false;;
