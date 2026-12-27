(* ========================================================================= *)
(* The band of normalized horizontal momentum in the propagation lemma: a    *)
(* fixed window of normalized momenta, trimmed with the node height, and     *)
(* the propagation of band membership across a step                          *)
(* (RH_RESONANCE_PROPAGATE_WINDOW_BACKSTEP) and across a product with a      *)
(* controlled operand (RH_RESONANCE_PROPAGATE_WINDOW_STEP_CONTROLLER).       *)
(*                                                                           *)
(* Encoding. Pulse parameters are those of RH/rh_resonance_params.ml         *)
(* (p:num#real with rh_resonance_params q p; the parameter B is              *)
(* rh_resonance_params_b p, inverses are inv). The plane is the type real^2  *)
(* and the first (horizontal) coordinate of P is P$1.                        *)
(*  - A window is a pair w:real#real (its ends are FST w, SND w) with the    *)
(*    predicate rh_resonance_propagate_window q p w (eta <= FST w and        *)
(*    SND w <= q).                                                           *)
(*  - The trimmed window at height h is                                      *)
(*    rh_resonance_propagate_window_trims p w h (a real_interval) and the    *)
(*    band is rh_resonance_propagate_window_band p w i h (a set of points    *)
(*    of the plane); they use only the data of w and the parameter B of p.   *)
(*  - That trims and bands are antitone in the height is stated for          *)
(*    h <= h' with SUBSET.                                                   *)
(*                                                                           *)
(* The lemmas that use the conditions on w or p assume                       *)
(* rh_resonance_propagate_window q p w and rh_resonance_params q p.          *)
(*                                                                           *)
(* Priority: prioritize_real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 13 of the 14 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_resonance_params.ml";;
needs "RH/rh_resonance_geometry_tactic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Windows, trims and bands.                                                 *)
(* ------------------------------------------------------------------------- *)

let rh_resonance_propagate_window = new_definition
 `rh_resonance_propagate_window (q:num) (p:num#real) (w:real#real) <=>
        rh_resonance_params_eta p <= FST w /\ SND w <= &q`;;

let rh_resonance_propagate_window_trims = new_definition
 `rh_resonance_propagate_window_trims (p:num#real) (w:real#real) (h:num) =
        real_interval[FST w + &h * inv(rh_resonance_params_b p pow 8),
                      SND w - &h * inv(rh_resonance_params_b p pow 8)]`;;

let rh_resonance_propagate_window_band = new_definition
 `rh_resonance_propagate_window_band (p:num#real) (w:real#real) (i:num)
                                     (h:num) =
        {P:real^2 | P$1 / &i IN rh_resonance_propagate_window_trims p w h}`;;

(* ------------------------------------------------------------------------- *)
(* Two nonnegativity facts and the control estimate (internal).              *)
(* ------------------------------------------------------------------------- *)

let RH_RESONANCE_PROPAGATE_BAND_INV_NONNEG = prove
 (`!p. &0 <= inv(rh_resonance_params_b p pow 8)`,
  GEN_TAC THEN REWRITE_TAC[REAL_LE_INV_EQ; ARITH_RULE `8 = 4 * 2`;
    GSYM REAL_POW_POW; REAL_LE_POW_2]);;

let RH_RESONANCE_PROPAGATE_BAND_TRIM_NONNEG = prove
 (`!p h. &0 <= &h * inv(rh_resonance_params_b p pow 8)`,
  ASM_SIMP_TAC[REAL_LE_MUL; REAL_POS; RH_RESONANCE_PROPAGATE_BAND_INV_NONNEG]);;

let RH_RESONANCE_PROPAGATE_BAND_CONTROL = prove
 (`!B x. &1 <= B /\ B pow 6000 * abs x <= B pow 4 ==> abs x <= inv(B pow 8)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < B pow 8 /\ &0 < B pow 5992` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `B pow 4 <= B pow 5992` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `B pow 6000 * abs x = B pow 5992 * (abs x * B pow 8)`
  SUBST_ALL_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `abs x * B pow 8 <= &1` MP_TAC THENL
   [SUBGOAL_THEN `B pow 5992 * (abs x * B pow 8) <= B pow 5992 * &1` MP_TAC THENL
     [ASM_REAL_ARITH_TAC; ASM_SIMP_TAC[REAL_LE_LMUL_EQ]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM REAL_LE_RDIV_EQ; real_div; REAL_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* Antitonicity, and the bounds of a band.                                   *)
(* ------------------------------------------------------------------------- *)

let RH_RESONANCE_PROPAGATE_WINDOW_TRIMS_ANTITONE = prove
 (`!p w h h'.
        h <= h'
        ==> rh_resonance_propagate_window_trims p w h' SUBSET
            rh_resonance_propagate_window_trims p w h`,
  REPEAT GEN_TAC THEN ASM_SMT_TAC[rh_resonance_propagate_window_trims;
    IN_REAL_INTERVAL; REAL_LE_RMUL; REAL_OF_NUM_LE;
    RH_RESONANCE_PROPAGATE_BAND_INV_NONNEG]);;

let RH_RESONANCE_PROPAGATE_WINDOW_BAND_ANTITONE = prove
 (`!p w i h h'.
        h <= h'
        ==> rh_resonance_propagate_window_band p w i h' SUBSET
            rh_resonance_propagate_window_band p w i h`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP RH_RESONANCE_PROPAGATE_WINDOW_TRIMS_ANTITONE) THEN
  ASM_SIMP_TAC[rh_resonance_propagate_window_band; SUBSET; IN_ELIM_THM]);;

let RH_RESONANCE_PROPAGATE_WINDOW_BAND_BOUNDS = prove
 (`!p w i h P.
        P IN rh_resonance_propagate_window_band p w i h
        ==> FST w <= P$1 / &i /\ P$1 / &i <= SND w`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[rh_resonance_propagate_window_band; IN_ELIM_THM;
              rh_resonance_propagate_window_trims; IN_REAL_INTERVAL] THEN
  MP_TAC(SPEC_ALL RH_RESONANCE_PROPAGATE_BAND_TRIM_NONNEG) THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Bounds on the points of a band; the backstep and the controlled step.     *)
(* ------------------------------------------------------------------------- *)

let RH_RESONANCE_PROPAGATE_WINDOW_DIV_LE = prove
 (`!q p w i h P.
        rh_resonance_propagate_window q p w /\
        P IN rh_resonance_propagate_window_band p w i h
        ==> P$1 / &i <= &q`,
  ASM_SMT_TAC[rh_resonance_propagate_window;
    RH_RESONANCE_PROPAGATE_WINDOW_BAND_BOUNDS]);;

let RH_RESONANCE_PROPAGATE_WINDOW_ETA_LE = prove
 (`!q p w i h P.
        rh_resonance_params q p /\ rh_resonance_propagate_window q p w /\
        0 < i /\ P IN rh_resonance_propagate_window_band p w i h
        ==> rh_resonance_params_eta p <= P$1`,
  REWRITE_TAC[rh_resonance_propagate_window] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP RH_RESONANCE_PROPAGATE_WINDOW_BAND_BOUNDS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_RESONANCE_PARAMS_ETA_POS) THEN
  SUBGOAL_THEN `&1 <= &i` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &i` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `rh_resonance_params_eta p * &i` THEN CONJ_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    TRANS_TAC REAL_LE_TRANS `FST(w:real#real) * &i` THEN
    ASM_SIMP_TAC[REAL_LE_RMUL; REAL_LT_IMP_LE]]);;

let RH_RESONANCE_PROPAGATE_WINDOW_BACKSTEP = prove
 (`!p w h s t.
        t IN rh_resonance_propagate_window_trims p w (h + 1) /\
        abs(s - t) <= inv(rh_resonance_params_b p pow 8)
        ==> s IN rh_resonance_propagate_window_trims p w h`,
  ASM_SMT_TAC[rh_resonance_propagate_window_trims; IN_REAL_INTERVAL]);;

let RH_RESONANCE_PROPAGATE_WINDOW_STEP_CONTROLLER = prove
 (`!q p w i h (Px:real^2) (Py:real^2).
        rh_resonance_params q p /\ 0 < i /\
        Px + Py IN rh_resonance_propagate_window_band p w i (h + 1) /\
        rh_resonance_params_b p pow 6000 * abs(Px$1) <=
        rh_resonance_params_b p pow 4
        ==> Py IN rh_resonance_propagate_window_band p w i h`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[rh_resonance_propagate_window_band; IN_ELIM_THM;
              VECTOR_ADD_COMPONENT] THEN
  STRIP_TAC THEN MATCH_MP_TAC RH_RESONANCE_PROPAGATE_WINDOW_BACKSTEP THEN
  EXISTS_TAC `((Px:real^2)$1 + (Py:real^2)$1) / &i` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&1 <= rh_resonance_params_b p` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o MATCH_MP RH_RESONANCE_GEOMETRY_TACTIC_BOUNDS) THEN
    REAL_ARITH_TAC; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `abs((Px:real^2)$1)` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[real_div; GSYM REAL_SUB_RDISTRIB; REAL_ABS_MUL;
      REAL_ARITH `b - (a + b) = --a`; REAL_ABS_NEG] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    ASM_SMT_TAC[REAL_LE_LMUL; REAL_ABS_INV; REAL_INV_LE_1];
    MATCH_MP_TAC RH_RESONANCE_PROPAGATE_BAND_CONTROL THEN ASM_REWRITE_TAC[]]);;
