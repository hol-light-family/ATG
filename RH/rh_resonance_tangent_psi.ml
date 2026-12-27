(* ========================================================================= *)
(* A curved PL profile: the depth-conditioning profile psi, the finite       *)
(* maximum of the tangents at finitely many samples of the quadratic         *)
(* (1 - 3 q eta) t + eta t^2 on [1,q], with its bounds, convexity,           *)
(* Lipschitz constant 1 and the tangent cover with the curvature gap.        *)
(*                                                                           *)
(* Encoding. Pulse parameters are those of RH/rh_resonance_params.ml:        *)
(* p:num#real with rh_resonance_params q p; eta, w0, zeta are                *)
(* rh_resonance_params_eta p, _w0 p, _zeta p. Tangents and covers are those  *)
(* of RH/rh_resonance_tangent_defs.ml. The number q is an explicit           *)
(* argument: rh_resonance_params_psi q p t.                                  *)
(*  - The samples (a chosen finite w0/2-net of [1,q] in [1,q]) are           *)
(*    rh_resonance_params_samples q p (Hilbert choice); the slope, the       *)
(*    intercept and the tangent line at a sample a are                       *)
(*    rh_resonance_params_slope_at q p a, rh_resonance_params_intercept p a, *)
(*    rh_resonance_params_line q p a t; psi t is the sup of the image.       *)
(*  - Convexity is psi real_convex_on (:real). The Lipschitz constant 1 is   *)
(*    written out: abs(psi x - psi y) <= abs(x - y).                         *)
(*  - RH_RESONANCE_PARAMS_PSI_IS_MAX is stated with a finite nonempty set s  *)
(*    of reals, functions a, b and sup of the image.                         *)
(*  - The theorems assume rh_resonance_params q p. The lemmas                *)
(*    RH_RESONANCE_TANGENT_PSI_... are the steps of the proofs: parameter    *)
(*    bounds (_PARAMS, _FACTS), the sampling net (_NET, _SAMPLES), the       *)
(*    tangent lines (_LINE_LE, _ACTIVE, _LINE_FORMULA, _SLOPE_MEM,           *)
(*    _INTERCEPT_NONPOS) and the gap (_GAP).                                 *)
(*                                                                           *)
(* Priority: prioritize_real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_resonance_tangent_defs.ml";;
needs "RH/rh_resonance_geometry_tactic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Samples, tangent lines and the profile.                                   *)
(* ------------------------------------------------------------------------- *)

let rh_resonance_params_samples = new_definition
 `rh_resonance_params_samples (q:num) (p:num#real) =
        @s. FINITE s /\ (!a. a IN s ==> a IN real_interval[&1,&q]) /\
            (!t. t IN real_interval[&1,&q]
                 ==> ?a. a IN s /\
                         abs(t - a) < rh_resonance_params_w0 p / &2)`;;

let rh_resonance_params_slope_at = new_definition
 `rh_resonance_params_slope_at (q:num) (p:num#real) (a:real) =
        &1 - &3 * &q * rh_resonance_params_eta p +
        &2 * rh_resonance_params_eta p * a`;;

let rh_resonance_params_intercept = new_definition
 `rh_resonance_params_intercept (p:num#real) (a:real) =
        --(rh_resonance_params_eta p * a pow 2)`;;

let rh_resonance_params_line = new_definition
 `rh_resonance_params_line (q:num) (p:num#real) (a:real) (t:real) =
        rh_resonance_params_slope_at q p a * t +
        rh_resonance_params_intercept p a`;;

let rh_resonance_params_psi = new_definition
 `rh_resonance_params_psi (q:num) (p:num#real) (t:real) =
        sup (IMAGE (\a. rh_resonance_params_line q p a t)
                   (rh_resonance_params_samples q p))`;;

(* ------------------------------------------------------------------------- *)
(* Lemmas: parameter bounds, the sampling net, the tangent lines and the     *)
(* gap.                                                                      *)
(* ------------------------------------------------------------------------- *)

let RH_RESONANCE_TANGENT_PSI_PARAMS = prove
 (`!q p. rh_resonance_params q p
         ==> &0 < inv(rh_resonance_params_b p) /\
             inv(rh_resonance_params_b p) <= &1 / &10000 /\
             &q * inv(rh_resonance_params_b p) <= &1 / &100 /\
             &2 <= &q /\
             rh_resonance_params_eta p = inv(rh_resonance_params_b p) pow 2 /\
             rh_resonance_params_w0 p = inv(rh_resonance_params_b p) pow 15 /\
             rh_resonance_params_zeta p = inv(rh_resonance_params_b p) pow 40`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_RESONANCE_PARAMS_B_POS) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RH_RESONANCE_GEOMETRY_TACTIC_BOUNDS) THEN
  REWRITE_TAC[rh_resonance_params_eta; rh_resonance_params_w0;
              rh_resonance_params_zeta; REAL_POW_INV] THEN
  CONV_TAC(ONCE_DEPTH_CONV REAL_RAT_REDUCE_CONV) THEN
  STRIP_TAC THEN ASM_SIMP_TAC[REAL_OF_NUM_LE; REAL_LT_INV] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LE_INV2];
    ASM_SIMP_TAC[GSYM real_div; REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC]);;

let RH_RESONANCE_TANGENT_PSI_FACTS = prove
 (`!q p. rh_resonance_params q p
         ==> &0 < rh_resonance_params_eta p /\
             &0 < rh_resonance_params_w0 p /\
             rh_resonance_params_w0 p <= rh_resonance_params_eta p /\
             rh_resonance_params_w0 p <= &1 /\
             &0 <= &1 - &3 * &q * rh_resonance_params_eta p /\
             &0 < rh_resonance_params_zeta p /\
             rh_resonance_params_zeta p <=
             rh_resonance_params_eta p *
             (rh_resonance_params_w0 p pow 2 -
              (rh_resonance_params_w0 p / &2) pow 2) /\
             &1 <= &q`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_TANGENT_PSI_PARAMS) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `&0 < inv(rh_resonance_params_b p)` THEN
  UNDISCH_TAC `inv(rh_resonance_params_b p) <= &1 / &10000` THEN
  UNDISCH_TAC `&q * inv(rh_resonance_params_b p) <= &1 / &100` THEN
  UNDISCH_TAC `&2 <= &q` THEN
  SPEC_TAC(`inv(rh_resonance_params_b p)`,`e:real`) THEN
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC REAL_POW_MONO_INV THEN
    REPEAT CONJ_TAC THEN (ARITH_TAC ORELSE ASM_REAL_ARITH_TAC);
    MATCH_MP_TAC REAL_POW_1_LE THEN ASM_REAL_ARITH_TAC;
    SUBGOAL_THEN `(&q * e) * e <= (&1 / &100) * (&1 / &10000)` MP_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_MUL2; REAL_LE_MUL; REAL_POS; REAL_LT_IMP_LE];
      REWRITE_TAC[REAL_POW_2] THEN REAL_ARITH_TAC];
    MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[REAL_POW_DIV; REAL_POW_POW] THEN
    CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
    SUBGOAL_THEN `e pow 40 = e pow 8 * (e pow 2 * e pow 30) /\
                  e pow 2 * (e pow 30 - e pow 30 / &2 pow 2) =
                  &3 / &4 * (e pow 2 * e pow 30)`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `e pow 1` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_POW_MONO_INV THEN
        REPEAT CONJ_TAC THEN (ARITH_TAC ORELSE ASM_REAL_ARITH_TAC);
        REWRITE_TAC[REAL_POW_1] THEN ASM_REAL_ARITH_TAC];
      ASM_SMT_TAC[REAL_LE_MUL; REAL_POW_LE]];
    ASM_REAL_ARITH_TAC]);;

let RH_RESONANCE_TANGENT_PSI_NET = prove
 (`!q d. &1 <= &q /\ &0 < d
         ==> ?s. FINITE s /\ (!a. a IN s ==> a IN real_interval[&1,&q]) /\
                 (!t. t IN real_interval[&1,&q]
                      ==> ?a. a IN s /\ abs(t - a) < d)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `(&q - &1) / d` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  EXISTS_TAC `IMAGE (\k. min (&q) (&1 + &k * d)) {k | k <= N}` THEN
  SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LE; FORALL_IN_IMAGE; IN_ELIM_THM;
           IN_REAL_INTERVAL; EXISTS_IN_IMAGE] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL];
    ALL_TAC] THEN
  X_GEN_TAC `t:real` THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= (t - &1) / d` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_TAC `k:num` o MATCH_MP FLOOR_POS) THEN
  EXISTS_TAC `k:num` THEN
  SUBGOAL_THEN `&k * d <= t - &1 /\ t - &1 < (&k + &1) * d`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[REAL_LE_RDIV_EQ; REAL_LT_LDIV_EQ; FLOOR]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN
    TRANS_TAC REAL_LE_TRANS `(&q - &1) / d` THEN
    ASM_SMT_TAC[FLOOR; REAL_LE_TRANS; REAL_LE_DIV2_EQ];
    ASM_REAL_ARITH_TAC]);;

let RH_RESONANCE_TANGENT_PSI_SAMPLES = prove
 (`!q p. rh_resonance_params q p
         ==> FINITE (rh_resonance_params_samples q p) /\
             ~(rh_resonance_params_samples q p = {}) /\
             (!a. a IN rh_resonance_params_samples q p
                  ==> a IN real_interval[&1,&q]) /\
             (!t. t IN real_interval[&1,&q]
                  ==> ?a. a IN rh_resonance_params_samples q p /\
                          abs(t - a) < rh_resonance_params_w0 p / &2)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_TANGENT_PSI_PARAMS) THEN
  SUBGOAL_THEN
   `FINITE (rh_resonance_params_samples q p) /\
    (!a. a IN rh_resonance_params_samples q p
         ==> a IN real_interval[&1,&q]) /\
    (!t. t IN real_interval[&1,&q]
         ==> ?a. a IN rh_resonance_params_samples q p /\
                 abs(t - a) < rh_resonance_params_w0 p / &2)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[rh_resonance_params_samples] THEN CONV_TAC SELECT_CONV THEN
    MATCH_MP_TAC RH_RESONANCE_TANGENT_PSI_NET THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LT_DIV; REAL_OF_NUM_LT; ARITH; REAL_POW_LT];
    ASM_REWRITE_TAC[]] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `&1`) THEN
  REWRITE_TAC[IN_REAL_INTERVAL; REAL_LE_REFL] THEN
  ASM_SMT_TAC[]);;

let RH_RESONANCE_TANGENT_PSI_LINE_LE = prove
 (`!q p a t. rh_resonance_params q p /\ a IN rh_resonance_params_samples q p
             ==> rh_resonance_params_line q p a t <=
                 rh_resonance_params_psi q p t`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_TANGENT_PSI_SAMPLES) THEN
  REWRITE_TAC[rh_resonance_params_psi] THEN
  MP_TAC(ISPEC `IMAGE (\a. rh_resonance_params_line q p a t)
                      (rh_resonance_params_samples q p)` SUP_FINITE) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY; FORALL_IN_IMAGE]);;

let RH_RESONANCE_TANGENT_PSI_ACTIVE = prove
 (`!q p t. rh_resonance_params q p
           ==> ?a. a IN rh_resonance_params_samples q p /\
                   rh_resonance_params_psi q p t =
                   rh_resonance_params_line q p a t`,
  ASM_SMT_TAC[RH_RESONANCE_TANGENT_PSI_SAMPLES; rh_resonance_params_psi;
    SUP_FINITE; FINITE_IMAGE; IMAGE_EQ_EMPTY; IN_IMAGE]);;

let RH_RESONANCE_TANGENT_PSI_LINE_FORMULA = prove
 (`!q p a t. rh_resonance_params_line q p a t =
             (&1 - &3 * &q * rh_resonance_params_eta p) * t +
             rh_resonance_params_eta p * (t pow 2 - (t - a) pow 2)`,
  REWRITE_TAC[rh_resonance_params_line; rh_resonance_params_slope_at;
              rh_resonance_params_intercept] THEN
  REAL_ARITH_TAC);;

let RH_RESONANCE_TANGENT_PSI_SLOPE_MEM = prove
 (`!q p a. rh_resonance_params q p /\ a IN real_interval[&1,&q]
           ==> &0 <= rh_resonance_params_slope_at q p a /\
               rh_resonance_params_slope_at q p a <= &1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_TANGENT_PSI_FACTS) THEN
  REWRITE_TAC[rh_resonance_params_slope_at] THEN
  SUBGOAL_THEN `&0 <= rh_resonance_params_eta p * a /\
                rh_resonance_params_eta p * a <=
                rh_resonance_params_eta p * &q /\
                &0 <= rh_resonance_params_eta p * &q`
  MP_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL; REAL_LE_LMUL];
    ASM_REAL_ARITH_TAC]);;

let RH_RESONANCE_TANGENT_PSI_INTERCEPT_NONPOS = prove
 (`!q p a. rh_resonance_params q p
           ==> rh_resonance_params_intercept p a <= &0`,
  ASM_SMT_TAC[RH_RESONANCE_TANGENT_PSI_FACTS; rh_resonance_params_intercept;
    REAL_LE_MUL; REAL_LE_POW_2]);;

let RH_RESONANCE_TANGENT_PSI_GAP = prove
 (`!q p t a. rh_resonance_params q p /\ t IN real_interval[&1,&q] /\
             rh_resonance_params_w0 p <= abs(t - a)
             ==> rh_resonance_params_line q p a t +
                 rh_resonance_params_zeta p <=
                 rh_resonance_params_psi q p t`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_TANGENT_PSI_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_TANGENT_PSI_SAMPLES) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:real` STRIP_ASSUME_TAC) THEN
  TRANS_TAC REAL_LE_TRANS `rh_resonance_params_line q p b t` THEN
  ASM_SIMP_TAC[RH_RESONANCE_TANGENT_PSI_LINE_LE;
    RH_RESONANCE_TANGENT_PSI_LINE_FORMULA] THEN
  SUBGOAL_THEN `rh_resonance_params_w0 p pow 2 <= (t - a) pow 2 /\
                (t - b) pow 2 <= (rh_resonance_params_w0 p / &2) pow 2`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_LE_SQUARE_ABS] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_resonance_params_eta p *
    (rh_resonance_params_w0 p pow 2 - (rh_resonance_params_w0 p / &2) pow 2) <=
    rh_resonance_params_eta p * ((t - a) pow 2 - (t - b) pow 2)`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The profile as a finite maximum; upper and lower bounds.                  *)
(* ------------------------------------------------------------------------- *)

let RH_RESONANCE_PARAMS_PSI_IS_MAX = prove
 (`!q p. rh_resonance_params q p
         ==> ?(s:real->bool) (a:real->real) (b:real->real).
                FINITE s /\ ~(s = {}) /\
                !t. rh_resonance_params_psi q p t =
                    sup (IMAGE (\i. a i * t + b i) s)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_TANGENT_PSI_SAMPLES) THEN
  MAP_EVERY EXISTS_TAC
   [`rh_resonance_params_samples q p`; `rh_resonance_params_slope_at q p`;
    `rh_resonance_params_intercept p`] THEN
  ASM_REWRITE_TAC[rh_resonance_params_psi; rh_resonance_params_line]);;

let RH_RESONANCE_PARAMS_PSI_UPPER = prove
 (`!q p t. rh_resonance_params q p /\ &0 <= t
           ==> rh_resonance_params_psi q p t <= t`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `a:real` STRIP_ASSUME_TAC o SPEC `t:real` o
    MATCH_MP RH_RESONANCE_TANGENT_PSI_ACTIVE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_TANGENT_PSI_SAMPLES) THEN
  MP_TAC(SPEC_ALL RH_RESONANCE_TANGENT_PSI_SLOPE_MEM) THEN
  MP_TAC(SPEC_ALL RH_RESONANCE_TANGENT_PSI_INTERCEPT_NONPOS) THEN
  ASM_SIMP_TAC[rh_resonance_params_line] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(REAL_ARITH `x <= t /\ c <= &0 ==> x + c <= t`) THEN
  ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]);;

let RH_RESONANCE_PARAMS_PSI_LOWER = prove
 (`!q p t. rh_resonance_params q p /\ &1 <= t /\ t <= &q
           ==> (&1 - &3 * &q * rh_resonance_params_eta p) * t <=
               rh_resonance_params_psi q p t`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_TANGENT_PSI_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_TANGENT_PSI_SAMPLES) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:real`) THEN
  ASM_REWRITE_TAC[IN_REAL_INTERVAL] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:real` STRIP_ASSUME_TAC) THEN
  TRANS_TAC REAL_LE_TRANS `rh_resonance_params_line q p b t` THEN
  ASM_SMT_TAC[RH_RESONANCE_TANGENT_PSI_LINE_LE;
    RH_RESONANCE_TANGENT_PSI_LINE_FORMULA; REAL_LE_MUL; REAL_SUB_LE;
    REAL_LE_SQUARE_ABS]);;

let RH_RESONANCE_PARAMS_PSI_NONNEG = prove
 (`!q p t. rh_resonance_params q p /\ &1 <= t /\ t <= &q
           ==> &0 <= rh_resonance_params_psi q p t`,
  ASM_SMT_TAC[RH_RESONANCE_PARAMS_PSI_LOWER; REAL_LE_MUL;
    RH_RESONANCE_TANGENT_PSI_FACTS]);;

(* ------------------------------------------------------------------------- *)
(* Convexity, the Lipschitz constant 1 and the tangent cover.                *)
(* ------------------------------------------------------------------------- *)

let RH_RESONANCE_PARAMS_PSI_CONVEX = prove
 (`!q p. rh_resonance_params q p
         ==> (rh_resonance_params_psi q p) real_convex_on (:real)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[real_convex_on; IN_UNIV] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `a:real` STRIP_ASSUME_TAC o
    SPEC `u * x + v * y` o MATCH_MP RH_RESONANCE_TANGENT_PSI_ACTIVE) THEN
  ASM_REWRITE_TAC[] THEN
  TRANS_TAC REAL_LE_TRANS `u * rh_resonance_params_line q p a x + v *
    rh_resonance_params_line q p a y` THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `v = &1 - u` SUBST1_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[rh_resonance_params_line] THEN REAL_ARITH_TAC;
    ASM_SMT_TAC[REAL_LE_ADD2; REAL_LE_LMUL; RH_RESONANCE_TANGENT_PSI_LINE_LE]]);;

let RH_RESONANCE_PARAMS_PSI_LIPSCHITZ = prove
 (`!q p x y.
        rh_resonance_params q p
        ==> abs(rh_resonance_params_psi q p x - rh_resonance_params_psi q p y)
            <= abs(x - y)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!x y. rh_resonance_params_psi q p x - rh_resonance_params_psi q p y <=
          abs(x - y)`
  MP_TAC THENL
   [ALL_TAC;
    DISCH_THEN(fun th -> MP_TAC(SPECL [`x:real`; `y:real`] th) THEN
                         MP_TAC(SPECL [`y:real`; `x:real`] th)) THEN
    REAL_ARITH_TAC] THEN
  REPEAT GEN_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `a:real` STRIP_ASSUME_TAC o
    SPEC `x:real` o MATCH_MP RH_RESONANCE_TANGENT_PSI_ACTIVE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_TANGENT_PSI_SAMPLES) THEN
  MP_TAC(SPECL [`q:num`; `p:num#real`; `a:real`; `y:real`]
    RH_RESONANCE_TANGENT_PSI_LINE_LE) THEN
  MP_TAC(SPEC_ALL RH_RESONANCE_TANGENT_PSI_SLOPE_MEM) THEN
  ASM_SIMP_TAC[rh_resonance_params_line] THEN REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `rh_resonance_params_slope_at q p a * (x - y)` THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `rh_resonance_params_slope_at q p a * abs(x - y)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC]);;

let RH_RESONANCE_PARAMS_PSI_COVER = prove
 (`!q p. rh_resonance_params q p
         ==> rh_resonance_tangent_cover q p (rh_resonance_params_psi q p)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_TANGENT_PSI_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_TANGENT_PSI_SAMPLES) THEN
  REWRITE_TAC[rh_resonance_tangent_cover] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[IN_REAL_INTERVAL; RH_RESONANCE_PARAMS_PSI_UPPER];
    ALL_TAC] THEN
  EXISTS_TAC `IMAGE (\a. rh_resonance_params_slope_at q p a,
                         rh_resonance_params_intercept p a, a)
                    {a | a IN rh_resonance_params_samples q p /\
                         a IN real_interval[&1 + rh_resonance_params_eta p,
                                            &q - rh_resonance_params_eta p]}` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[FINITE_IMAGE; FINITE_SUBSET];
    REWRITE_TAC[FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    ASM_SMT_TAC[rh_resonance_tangent; rh_resonance_tangent_a;
      rh_resonance_tangent_c; rh_resonance_tangent_t0;
      RH_RESONANCE_TANGENT_PSI_INTERCEPT_NONPOS; IN_REAL_INTERVAL;
      RH_RESONANCE_TANGENT_PSI_SLOPE_MEM; rh_resonance_params_line;
      RH_RESONANCE_TANGENT_PSI_LINE_LE; RH_RESONANCE_TANGENT_PSI_GAP];
    ALL_TAC] THEN
  X_GEN_TAC `t:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `a:real` STRIP_ASSUME_TAC o SPEC `t:real` o
    MATCH_MP RH_RESONANCE_TANGENT_PSI_ACTIVE) THEN
  SUBGOAL_THEN `abs(t - a) < rh_resonance_params_w0 p` ASSUME_TAC THENL
   [MP_TAC(SPEC_ALL RH_RESONANCE_TANGENT_PSI_GAP) THEN
    ASM_REWRITE_TAC[IN_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[EXISTS_IN_IMAGE; IN_ELIM_THM] THEN EXISTS_TAC `a:real` THEN
  ASM_SMT_TAC[rh_resonance_tangent_a; rh_resonance_tangent_c;
    rh_resonance_params_line]);;
