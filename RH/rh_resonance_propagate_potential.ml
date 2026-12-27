(* ========================================================================= *)
(* The convex potential (the target of probe-depth propagation at degree i,  *)
(* as in the ERH paper) and the window of normalized horizontal momenta      *)
(* used for depth propagation, with the numerical properties used through    *)
(* multiplication (Jensen) and the controller (a Lipschitz shift paid by     *)
(* the support of a wide cell).                                              *)
(*                                                                           *)
(*   rh_resonance_propagate_depth_window q p     the depth window            *)
(*   RH_RESONANCE_PROPAGATE_DEPTH_WINDOW         it is a window              *)
(*   RH_RESONANCE_PROPAGATE_DEPTH_WINDOW_TRIMS   an interval in its trims    *)
(*   rh_resonance_propagate_potential q p i P    the potential at degree i   *)
(*   RH_RESONANCE_PROPAGATE_POTENTIAL_LE         its bound on the band       *)
(*   RH_RESONANCE_PROPAGATE_POTENTIAL_SUCC       from degree i to i + 1      *)
(*   RH_RESONANCE_PROPAGATE_LIPSCHITZ_SHIFT      the Lipschitz shift         *)
(*   RH_RESONANCE_PROPAGATE_POTENTIAL_SHIFT      the shift of the potential  *)
(*                                                                           *)
(* Encoding (RH/rh_resonance_propagate_band.ml,                              *)
(* RH/rh_resonance_tangent_psi.ml and                                        *)
(* RH/rh_resonance_propagate_engine.ml).                                     *)
(* - A window is a pair w:real#real with rh_resonance_propagate_window q p   *)
(*   w; the depth window is the pair (1 + eta/4, q - eta/4), and that it is  *)
(*   a window is RH_RESONANCE_PROPAGATE_DEPTH_WINDOW. Closed intervals are   *)
(*   real_interval.                                                          *)
(* - psi is rh_resonance_params_psi q p (so q is explicit), c is             *)
(*   rh_resonance_params_c p, the horizontal coordinate of P is P$1, and i   *)
(*   and q enter as &i and &q (division by &0 is 0).                         *)
(* - A wide cell is K with rh_resonance_propagate_wide p K; its support at   *)
(*   X is rh_pl_fun (rh_cell_support K) X. The shift lemmas do not need      *)
(*   that K is a cell.                                                       *)
(* - Every lemma assumes rh_resonance_params q p.                            *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_resonance_propagate_engine.ml";;
needs "RH/rh_resonance_tangent_psi.ml";;
needs "RH/rh_resonance_geometry_tactic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The depth window.                                                         *)
(* ------------------------------------------------------------------------- *)

let rh_resonance_propagate_depth_window = new_definition
 `rh_resonance_propagate_depth_window (q:num) (p:num#real) =
    (&1 + rh_resonance_params_eta p / &4, &q - rh_resonance_params_eta p / &4)`;;

let RH_RESONANCE_PROPAGATE_POTENTIAL_BPOW = prove
 (`!q (p:num#real) m n.
        rh_resonance_params q p /\ m <= n
        ==> rh_resonance_params_b p pow m <= rh_resonance_params_b p pow n`,
  ASM_SMT_TAC[REAL_POW_MONO; RH_RESONANCE_GEOMETRY_TACTIC_BOUNDS]);;

let RH_RESONANCE_PROPAGATE_DEPTH_WINDOW = prove
 (`!q (p:num#real).
        rh_resonance_params q p
        ==> rh_resonance_propagate_window q p
              (rh_resonance_propagate_depth_window q p)`,
  ASM_SMT_TAC[rh_resonance_propagate_window; rh_resonance_propagate_depth_window;
    RH_RESONANCE_PARAMS_ETA_POS; rh_resonance_params_eta; REAL_INV_LE_1;
    RH_RESONANCE_PROPAGATE_POTENTIAL_BPOW]);;

let RH_RESONANCE_PROPAGATE_DEPTH_WINDOW_TRIMS = prove
 (`!q (p:num#real) h.
        rh_resonance_params q p /\ h <= 4 * rh_resonance_params_k p
        ==> real_interval[&1 + rh_resonance_params_eta p / &2,
                          &q - rh_resonance_params_eta p / &2] SUBSET
            rh_resonance_propagate_window_trims p
              (rh_resonance_propagate_depth_window q p) h`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rh_resonance_propagate_window_trims;
              rh_resonance_propagate_depth_window] THEN
  SUBGOAL_THEN `&h * inv(rh_resonance_params_b p pow 8) <=
                rh_resonance_params_eta p / &4`
  MP_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[SUBSET; IN_REAL_INTERVAL] THEN REAL_ARITH_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_GEOMETRY_TACTIC_BOUNDS) THEN
  ABBREV_TAC `B = rh_resonance_params_b p` THEN
  SUBGOAL_THEN `&0 < B` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&h <= &4 * B` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&16 <= B pow 5` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `(&10 pow 4) pow 5` THEN
    CONJ_TAC THENL [CONV_TAC REAL_RAT_REDUCE_CONV; ALL_TAC] THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[rh_resonance_params_eta] THEN
  MATCH_MP_TAC REAL_LE_RCANCEL_IMP THEN EXISTS_TAC `&4 * B pow 8` THEN
  SUBGOAL_THEN `&0 < B pow 2 /\ &0 < B pow 8` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_POW_LT]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(&h * inv(B pow 8)) * (&4 * B pow 8) = &4 * &h /\
                (inv(B pow 2) / &4) * (&4 * B pow 8) = B pow 6`
  (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN UNDISCH_TAC `&0 < B` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `&16 * B` THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `B pow 6 = B pow 5 * B` SUBST1_TAC THENL
   [CONV_TAC REAL_RING; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The potential.                                                            *)
(* ------------------------------------------------------------------------- *)

let rh_resonance_propagate_potential = new_definition
 `rh_resonance_propagate_potential (q:num) (p:num#real) (i:num) (P:real^2) =
    rh_resonance_params_c p * &i * rh_resonance_params_psi q p (P$1 / &i)`;;

let RH_RESONANCE_PROPAGATE_POTENTIAL_C_BOUND = prove
 (`!q (p:num#real) i.
        rh_resonance_params q p /\ i <= rh_resonance_params_k p
        ==> rh_resonance_params_c p * &i * &q <= &1`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_GEOMETRY_TACTIC_BOUNDS) THEN
  MP_TAC(SPECL [`q:num`; `p:num#real`; `2`; `60`]
    RH_RESONANCE_PROPAGATE_POTENTIAL_BPOW) THEN
  ASM_REWRITE_TAC[ARITH; rh_resonance_params_c] THEN
  ABBREV_TAC `B = rh_resonance_params_b p` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&i * &q <= B pow 2` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_POW_2; REAL_LE_MUL2];
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_MUL_SYM; real_div; REAL_LE_LDIV_EQ; REAL_POW_LT]);;

let RH_RESONANCE_PROPAGATE_POTENTIAL_LE = prove
 (`!q (p:num#real) i h (P:real^2).
        rh_resonance_params q p /\ i <= rh_resonance_params_k p /\
        P IN rh_resonance_propagate_window_band p
               (rh_resonance_propagate_depth_window q p) i h
        ==> rh_resonance_propagate_potential q p i P <=
            rh_resonance_params_b p pow 4`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[rh_resonance_propagate_window_band; IN_ELIM_THM;
              rh_resonance_propagate_window_trims;
              rh_resonance_propagate_depth_window; IN_REAL_INTERVAL] THEN
  STRIP_TAC THEN REWRITE_TAC[rh_resonance_propagate_potential] THEN
  TRANS_TAC REAL_LE_TRANS `rh_resonance_params_c p * &i * &q` THEN
  ASM_SMT_TAC[REAL_LE_LMUL; RH_RESONANCE_PARAMS_PSI_UPPER;
    RH_RESONANCE_PROPAGATE_POTENTIAL_C_BOUND; REAL_POW_LE_1;
    RH_RESONANCE_GEOMETRY_TACTIC_BOUNDS; REAL_LE_MUL; REAL_LE_INV_EQ;
      RH_RESONANCE_PARAMS_ETA_POS;
      RH_RESONANCE_PARAMS_C_POS]);;

let RH_RESONANCE_PROPAGATE_POTENTIAL_SUCC = prove
 (`!q (p:num#real) (X:real^2) (Y:real^2) i.
        rh_resonance_params q p /\ 0 < i
        ==> rh_resonance_propagate_potential q p (i + 1) (X + Y) <=
            rh_resonance_propagate_potential q p 1 X +
            rh_resonance_propagate_potential q p i Y`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rh_resonance_propagate_potential; VECTOR_ADD_COMPONENT;
              REAL_DIV_1; GSYM REAL_OF_NUM_ADD] THEN
  MP_TAC(SPEC_ALL RH_RESONANCE_PARAMS_PSI_CONVEX) THEN
  ASM_REWRITE_TAC[real_convex_on; IN_UNIV] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`(X:real^2)$1`; `(Y:real^2)$1 / &i`; `inv(&i + &1)`; `&i / (&i + &1)`]) THEN
  SUBGOAL_THEN `&0 < &i` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `inv(&i + &1) * (X:real^2)$1 + (&i / (&i + &1)) * ((Y:real^2)$1 / &i) =
    (X$1 + Y$1) / (&i + &1) /\
    inv(&i + &1) + &i / (&i + &1) = &1`
  (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN UNDISCH_TAC `&0 < &i` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[REAL_LE_DIV];
    ALL_TAC] THEN
  DISCH_TAC THEN
  TRANS_TAC REAL_LE_TRANS `rh_resonance_params_c p * (&i + &1) * (inv(&i + &1) *
    rh_resonance_params_psi q p ((X:real^2)$1) + &i / (&i + &1) *
    rh_resonance_params_psi q p ((Y:real^2)$1 / &i))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LE_LMUL; RH_RESONANCE_PARAMS_C_POS];
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN UNDISCH_TAC `&0 < &i` THEN
    CONV_TAC REAL_FIELD]);;

let RH_RESONANCE_PROPAGATE_LIPSCHITZ_SHIFT = prove
 (`!q (p:num#real) (g:real->real) K (X:real^2) (Y:real^2) d.
        rh_resonance_params q p /\
        (!t u. g t - g u <= rh_resonance_params_b p pow 4 * abs(t - u)) /\
        rh_resonance_propagate_wide p K /\ &0 < d
        ==> rh_resonance_params_c p * d * g ((X + Y)$1 / d) <=
            rh_pl_fun (rh_cell_support K) X +
            rh_resonance_params_c p * d * g (Y$1 / d)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `X:real^2` o
    REWRITE_RULE[rh_resonance_propagate_wide]) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`((X:real^2) + Y)$1 / d`; `(Y:real^2)$1 / d`]) THEN
  SUBGOAL_THEN `((X:real^2) + Y)$1 / d - (Y:real^2)$1 / d = X$1 / d`
  SUBST1_TAC THENL
   [REWRITE_TAC[VECTOR_ADD_COMPONENT] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ARITH `&0 < d ==> abs d = d`] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_GEOMETRY_TACTIC_BOUNDS) THEN
  SUBGOAL_THEN `&0 < rh_resonance_params_c p` ASSUME_TAC THENL
   [ASM_MESON_TAC[RH_RESONANCE_PARAMS_C_POS]; ALL_TAC] THEN
  SUBGOAL_THEN `rh_resonance_params_c p * rh_resonance_params_b p pow 4 <=
                rh_resonance_params_b p pow 6000` ASSUME_TAC THENL
   [REWRITE_TAC[rh_resonance_params_c] THEN
    ABBREV_TAC `B = rh_resonance_params_b p` THEN
    SUBGOAL_THEN `&1 <= B pow 6000 /\ B pow 4 <= B pow 60`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC REAL_POW_LE_1 THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_POW_MONO THEN ASM_SMT_TAC[]];
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `&1` THEN
    ASM_SMT_TAC[REAL_MUL_SYM; real_div; REAL_LE_LDIV_EQ; REAL_POW_LT];
    ALL_TAC] THEN
  DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `rh_resonance_params_c p * d *
    (g (((X:real^2) + Y)$1 / d) - g ((Y:real^2)$1 / d)) <=
    (rh_resonance_params_c p * rh_resonance_params_b p pow 4) * abs(X$1)`
  MP_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `rh_resonance_params_c p * d * (rh_resonance_params_b p
      pow 4 * abs((X:real^2)$1) / d)` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[REAL_LE_LMUL];
      MATCH_MP_TAC REAL_EQ_IMP_LE THEN UNDISCH_TAC `&0 < d` THEN
      CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(rh_resonance_params_c p * rh_resonance_params_b p pow 4) *
    abs((X:real^2)$1) <=
    rh_resonance_params_b p pow 6000 * abs(X$1)`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS]; ALL_TAC] THEN
  ASM_SMT_TAC[]);;

let RH_RESONANCE_PROPAGATE_POTENTIAL_SHIFT = prove
 (`!q (p:num#real) K (X:real^2) (Y:real^2) i.
        rh_resonance_params q p /\ rh_resonance_propagate_wide p K /\ 0 < i
        ==> rh_resonance_propagate_potential q p i (X + Y) <=
            rh_pl_fun (rh_cell_support K) X +
            rh_resonance_propagate_potential q p i Y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_resonance_propagate_potential] THEN
  MATCH_MP_TAC RH_RESONANCE_PROPAGATE_LIPSCHITZ_SHIFT THEN
  EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[REAL_OF_NUM_LT] THEN
  REPEAT GEN_TAC THEN
  TRANS_TAC REAL_LE_TRANS `abs(t - u)` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RH_RESONANCE_PARAMS_PSI_LIPSCHITZ];
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
    ASM_SMT_TAC[REAL_LE_RMUL; REAL_POW_LE_1;
      RH_RESONANCE_GEOMETRY_TACTIC_BOUNDS]]);;
