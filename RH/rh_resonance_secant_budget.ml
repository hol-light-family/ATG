(* ========================================================================= *)
(* The two costs of the difference quotient for the probe increment (the     *)
(* section of that name of the ERH paper), with the extra input wall used    *)
(* to simplify the accounting: the tapered conditioning profile, the         *)
(* reflected bill, the q-adic shell, the available depth (wall, reclaimed    *)
(* baseline, secant gain on the aperture), the completion deficit, the       *)
(* homogeneous majorant, and the pointwise comparison                        *)
(*   completion deficit + reflected bill + gain <= major.                    *)
(*                                                                           *)
(* Encoding. Pulse parameters (p:num#real with rh_resonance_params q p),     *)
(* scales and psi: RH/rh_resonance_params.ml,                                *)
(* RH/rh_resonance_tangent_psi.ml; the aperture is rh_aperture of            *)
(* RH/rh_comparison_aperture.ml. A point is P:real^2 with the coordinates    *)
(* P$1, P$2; k enters as the real &(rh_resonance_params_k p); the shell and  *)
(* the target are set comprehensions (rh_resonance_secant_rho in a           *)
(* real_interval); the gain is a conditional, zero outside the target; that  *)
(* the reclaim vanishes outside the shell is stated as: nonzero at P         *)
(* implies P IN the shell (RH_RESONANCE_SECANT_RECLAIM_SUPPORT). The         *)
(* definitions take p, and q when they depend on it:                         *)
(* rh_resonance_secant_taper q p a s, _seed q p, _y_wall p, _bill q p,       *)
(* _rho p, _shell q p, _baseline q p, _reclaim q p, _beta q p, _band q p,    *)
(* _target q p, _gain q p, _wall p, _depth q p, _deficit q p, _major p.      *)
(*  - The Lipschitz bound of the taper (constant B^4) is written out with    *)
(*    abs (RH_RESONANCE_SECANT_TAPER_LIPSCHITZ); its continuity is           *)
(*    real_continuous_on (:real).                                            *)
(* The theorems assume rh_resonance_params q p where they need it. The       *)
(* lemmas RH_RESONANCE_SECANT_RHO_EQ, _RECLAIM_POS, _WALL_ZERO are internal. *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_resonance_tangent_psi.ml";;
needs "RH/rh_comparison_aperture.ml";;
needs "RH/rh_resonance_geometry_tactic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The horizontal probing profile.                                           *)
(* ------------------------------------------------------------------------- *)

let RH_RESONANCE_SECANT_KPOS = prove
 (`!q p. rh_resonance_params q p ==> &0 < &(rh_resonance_params_k p)`,
  ASM_SMT_TAC[RH_RESONANCE_PARAMS_K_POS; REAL_OF_NUM_LT]);;

let RH_RESONANCE_SECANT_QTWO = prove
 (`!q p. rh_resonance_params q p ==> &2 <= &q`,
  REWRITE_TAC[rh_resonance_params; REAL_OF_NUM_LE] THEN MESON_TAC[]);;

let RH_RESONANCE_SECANT_QONE = prove
 (`!q p. rh_resonance_params q p ==> &1 <= &q`,
  ASM_SMT_TAC[RH_RESONANCE_SECANT_QTWO]);;

let rh_resonance_secant_taper = new_definition
 `rh_resonance_secant_taper (q:num) (p:num#real) (a:real) (s:real) =
    max (min (rh_resonance_params_psi q p s)
             (rh_resonance_params_b p pow 4 *
              min (s - (&1 + a)) (&q - a - s)))
        (&0)`;;

let RH_RESONANCE_SECANT_B_LEMMA = prove
 (`!q p. rh_resonance_params q p
         ==> &0 < rh_resonance_params_b p /\ &1 <= rh_resonance_params_b p /\
             &10000 <= rh_resonance_params_b p /\
             &100 * &q <= rh_resonance_params_b p`,
  ASM_SMT_TAC[RH_RESONANCE_GEOMETRY_TACTIC_BOUNDS]);;

let RH_RESONANCE_SECANT_B_POW_LEMMA = prove
 (`!q p n. rh_resonance_params q p /\ 1 <= n
           ==> rh_resonance_params_b p <= rh_resonance_params_b p pow n /\
               &1 <= rh_resonance_params_b p pow n /\
               &0 < rh_resonance_params_b p pow n`,
  ASM_SMT_TAC[RH_RESONANCE_SECANT_B_LEMMA; REAL_POW_MONO]);;

let RH_RESONANCE_SECANT_TAPER_NONNEG = prove
 (`!q p a s. &0 <= rh_resonance_secant_taper q p a s`,
  REWRITE_TAC[rh_resonance_secant_taper] THEN REAL_ARITH_TAC);;

let RH_RESONANCE_SECANT_TAPER_POS = prove
 (`!q p a s.
        rh_resonance_params q p /\ &0 < rh_resonance_secant_taper q p a s
        ==> &1 + a < s /\ s < &q - a /\
            rh_resonance_secant_taper q p a s <=
            rh_resonance_params_psi q p s`,
  REPEAT GEN_TAC THEN ASM_SMT_TAC[RH_RESONANCE_SECANT_B_POW_LEMMA;
    rh_resonance_secant_taper; REAL_LT_MUL_EQ]);;

let RH_RESONANCE_SECANT_TAPER_EQ = prove
 (`!q p a s.
        rh_resonance_params q p /\ &0 <= a /\
        &1 + a + rh_resonance_params_eta p / &4 <= s /\
        s <= &q - a - rh_resonance_params_eta p / &4
        ==> rh_resonance_secant_taper q p a s = rh_resonance_params_psi q p s`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_SECANT_B_LEMMA) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_RESONANCE_PARAMS_ETA_POS) THEN
  MP_TAC(SPECL [`q:num`; `p:num#real`; `2`] RH_RESONANCE_SECANT_B_POW_LEMMA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH]; STRIP_TAC] THEN
  MP_TAC(SPECL [`q:num`; `p:num#real`; `4`] RH_RESONANCE_SECANT_B_POW_LEMMA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH]; STRIP_TAC] THEN
  MP_TAC(SPECL [`q:num`; `p:num#real`; `s:real`]
    RH_RESONANCE_PARAMS_PSI_UPPER) THEN
  MP_TAC(SPECL [`q:num`; `p:num#real`; `s:real`]
    RH_RESONANCE_PARAMS_PSI_NONNEG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN
   `&q <= rh_resonance_params_b p pow 4 * (rh_resonance_params_eta p / &4)`
  ASSUME_TAC THENL
   [REWRITE_TAC[rh_resonance_params_eta] THEN
    SUBGOAL_THEN
     `rh_resonance_params_b p pow 4 * (inv(rh_resonance_params_b p pow 2) / &4) =
      rh_resonance_params_b p pow 2 / &4`
    SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < rh_resonance_params_b p` THEN CONV_TAC REAL_FIELD;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_resonance_params_b p pow 4 * (rh_resonance_params_eta p / &4) <=
    rh_resonance_params_b p pow 4 * min (s - (&1 + a)) (&q - a - s)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[rh_resonance_secant_taper] THEN ASM_REAL_ARITH_TAC);;

let RH_RESONANCE_SECANT_TAPER_BDD = prove
 (`!q p a s.
        rh_resonance_params q p /\ &0 <= a
        ==> rh_resonance_secant_taper q p a s <= &q`,
  ASM_SMT_TAC[RH_RESONANCE_SECANT_TAPER_POS; RH_RESONANCE_PARAMS_PSI_UPPER]);;

let RH_RESONANCE_SECANT_LIP_LEMMA = prove
 (`!x1 x2 y1 y2 l:real.
        abs(x1 - x2) <= l /\ abs(y1 - y2) <= l
        ==> abs(max (min x1 y1) (&0) - max (min x2 y2) (&0)) <= l`,
  REAL_ARITH_TAC);;

let RH_RESONANCE_SECANT_TAPER_LIPSCHITZ = prove
 (`!q p a s t.
        rh_resonance_params q p
        ==> abs(rh_resonance_secant_taper q p a s -
                rh_resonance_secant_taper q p a t) <=
            rh_resonance_params_b p pow 4 * abs(s - t)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`q:num`; `p:num#real`; `4`] RH_RESONANCE_SECANT_B_POW_LEMMA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH]; STRIP_TAC] THEN
  MP_TAC(SPECL [`q:num`; `p:num#real`; `s:real`; `t:real`]
    RH_RESONANCE_PARAMS_PSI_LIPSCHITZ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `abs(s - t) <= rh_resonance_params_b p pow 4 * abs(s - t)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_MUL_LID; REAL_LE_RMUL];
    ALL_TAC] THEN
  REWRITE_TAC[rh_resonance_secant_taper] THEN
  MATCH_MP_TAC RH_RESONANCE_SECANT_LIP_LEMMA THEN CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_SUB_LDISTRIB; REAL_ABS_MUL] THEN
  SUBGOAL_THEN `abs(rh_resonance_params_b p pow 4) = rh_resonance_params_b p pow 4`
  SUBST1_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]);;

let RH_RESONANCE_SECANT_CONTINUOUS_TAPER = prove
 (`!q p a.
        rh_resonance_params q p
        ==> (rh_resonance_secant_taper q p a) real_continuous_on (:real)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[real_continuous_on; IN_UNIV] THEN
  X_GEN_TAC `x:real` THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`q:num`; `p:num#real`; `4`] RH_RESONANCE_SECANT_B_POW_LEMMA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH]; STRIP_TAC] THEN
  EXISTS_TAC `e / rh_resonance_params_b p pow 4` THEN
  ASM_SMT_TAC[REAL_LT_RDIV_EQ; RH_RESONANCE_SECANT_TAPER_LIPSCHITZ]);;

(* ------------------------------------------------------------------------- *)
(* The conditioning bill, the shell, the available depth and the deficit.    *)
(* ------------------------------------------------------------------------- *)

let rh_resonance_secant_seed = new_definition
 `rh_resonance_secant_seed (q:num) (p:num#real) (P:real^2) =
    rh_resonance_params_c p * rh_resonance_secant_taper q p (&0) (P$1)`;;

let rh_resonance_secant_y_wall = new_definition
 `rh_resonance_secant_y_wall (p:num#real) (P:real^2) =
    max (max (P$1 + P$2) (--(rh_resonance_params_t p) * P$1 - P$2)) (&0)`;;

let rh_resonance_secant_bill = new_definition
 `rh_resonance_secant_bill (q:num) (p:num#real) (P:real^2) =
    max (rh_resonance_secant_seed q p P - rh_resonance_secant_y_wall p P)
        (&0)`;;

let rh_resonance_secant_rho = new_definition
 `rh_resonance_secant_rho (p:num#real) (P:real^2) =
    max (abs(P$1)) (abs(P$2) / (rh_resonance_params_t p + &1)) /
    &(rh_resonance_params_k p)`;;

let rh_resonance_secant_shell = new_definition
 `rh_resonance_secant_shell (q:num) (p:num#real) =
    {P:real^2 | rh_resonance_secant_rho p P IN real_interval[&1,&q]}`;;

let rh_resonance_secant_baseline = new_definition
 `rh_resonance_secant_baseline (q:num) (p:num#real) (P:real^2) =
    (rh_resonance_params_c p * &(rh_resonance_params_k p)) *
    rh_resonance_secant_taper q p (&0) (P$1 / &(rh_resonance_params_k p))`;;

let rh_resonance_secant_reclaim = new_definition
 `rh_resonance_secant_reclaim (q:num) (p:num#real) (P:real^2) =
    max (rh_resonance_secant_baseline q p P -
         max (max (P$1 - P$2) (P$2 - rh_resonance_params_t p * P$1)) (&0))
        (&0)`;;

let rh_resonance_secant_beta = new_definition
 `rh_resonance_secant_beta (q:num) (p:num#real) =
    &1 - &3 * &q * rh_resonance_params_eta p`;;

let rh_resonance_secant_band = new_definition
 `rh_resonance_secant_band (q:num) (p:num#real) =
    real_interval[&1 + &2 * rh_resonance_params_eta p,
                  &q - &2 * rh_resonance_params_eta p]`;;

let rh_resonance_secant_target = new_definition
 `rh_resonance_secant_target (q:num) (p:num#real) =
    {P:real^2 | rh_resonance_secant_rho p P IN rh_resonance_secant_band q p}
    INTER rh_aperture`;;

let rh_resonance_secant_gain = new_definition
 `rh_resonance_secant_gain (q:num) (p:num#real) (P:real^2) =
    if P IN rh_resonance_secant_target q p
    then ((rh_resonance_params_c p * rh_resonance_params_sigma p) *
          rh_resonance_secant_beta q p) * P$1
    else &0`;;

let rh_resonance_secant_wall = new_definition
 `rh_resonance_secant_wall (p:num#real) (P:real^2) =
    max (--(rh_resonance_params_w p) * P$1) (&0)`;;

let rh_resonance_secant_depth = new_definition
 `rh_resonance_secant_depth (q:num) (p:num#real) (P:real^2) =
    (rh_resonance_secant_wall p P + rh_resonance_secant_reclaim q p P) +
    rh_resonance_secant_gain q p P`;;

let rh_resonance_secant_deficit = new_definition
 `rh_resonance_secant_deficit (q:num) (p:num#real) (P:real^2) =
    max ((P$2 - P$1) - rh_resonance_secant_depth q p P) (&0)`;;

let rh_resonance_secant_major = new_definition
 `rh_resonance_secant_major (p:num#real) (P:real^2) =
    max ((P$2 - P$1) - rh_resonance_secant_wall p P)
        (max (&2 * rh_resonance_params_c p * P$1 - max (P$1 - P$2) (&0))
             (&0))`;;

(* ------------------------------------------------------------------------- *)
(* Elementary facts.                                                         *)
(* ------------------------------------------------------------------------- *)

let RH_RESONANCE_SECANT_T_GE = prove
 (`!q p. rh_resonance_params q p ==> &3 <= rh_resonance_params_t p`,
  ASM_SMT_TAC[rh_resonance_params_t; RH_RESONANCE_SECANT_B_LEMMA;
    RH_RESONANCE_SECANT_B_POW_LEMMA]);;

let RH_RESONANCE_SECANT_W_GE = prove
 (`!q p. rh_resonance_params q p ==> &1 <= rh_resonance_params_w p`,
  ASM_SMT_TAC[rh_resonance_params_w; RH_RESONANCE_SECANT_B_POW_LEMMA]);;

let RH_RESONANCE_SECANT_SIGMA_LE = prove
 (`!q p. rh_resonance_params q p ==> rh_resonance_params_sigma p <= &1`,
  ASM_SMT_TAC[rh_resonance_params_sigma; REAL_INV_LE_1;
              RH_RESONANCE_SECANT_B_POW_LEMMA]);;

let RH_RESONANCE_SECANT_C_LE = prove
 (`!q p. rh_resonance_params q p ==> rh_resonance_params_c p <= &1`,
  ASM_SMT_TAC[rh_resonance_params_c; REAL_INV_LE_1;
              RH_RESONANCE_SECANT_B_POW_LEMMA]);;

let RH_RESONANCE_SECANT_BETA_NONNEG = prove
 (`!q p. rh_resonance_params q p ==> &0 <= rh_resonance_secant_beta q p`,
  ASM_SMT_TAC[rh_resonance_secant_beta; RH_RESONANCE_TANGENT_PSI_FACTS]);;

let RH_RESONANCE_SECANT_BETA_LE = prove
 (`!q p. rh_resonance_params q p ==> rh_resonance_secant_beta q p <= &1`,
  ASM_SMT_TAC[rh_resonance_secant_beta; RH_RESONANCE_PARAMS_ETA_POS; REAL_LE_MUL]);;

let RH_RESONANCE_SECANT_ETA_LEMMA = prove
 (`!q p. rh_resonance_params q p
         ==> &0 < rh_resonance_params_eta p /\
             rh_resonance_params_eta p <= &1 / &10000`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_TANGENT_PSI_PARAMS) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `&0 < inv(rh_resonance_params_b p)` THEN
  UNDISCH_TAC `inv(rh_resonance_params_b p) <= &1 / &10000` THEN
  SPEC_TAC(`inv(rh_resonance_params_b p)`,`e:real`) THEN
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[REAL_POW_2] THEN TRANS_TAC REAL_LE_TRANS `&1 * e` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]);;

let RH_RESONANCE_SECANT_ENDPOINTS = prove
 (`!q p. rh_resonance_params q p
         ==> &1 + &2 * rh_resonance_params_eta p <=
             &q - &2 * rh_resonance_params_eta p`,
  ASM_SMT_TAC[RH_RESONANCE_SECANT_ETA_LEMMA; RH_RESONANCE_SECANT_QTWO]);;

let RH_RESONANCE_SECANT_BAND_SUBSET = prove
 (`!q p. rh_resonance_params q p
         ==> rh_resonance_secant_band q p SUBSET real_interval[&1,&q]`,
  ASM_SMT_TAC[RH_RESONANCE_PARAMS_ETA_POS; rh_resonance_secant_band;
    IN_REAL_INTERVAL]);;

let RH_RESONANCE_SECANT_RHO_POS = prove
 (`!q p (P:real^2).
        rh_resonance_params q p /\ ~(P = vec 0)
        ==> &0 < rh_resonance_secant_rho p P`,
  ASM_SMT_TAC[rh_resonance_secant_rho; REAL_LT_DIV; RH_RESONANCE_SECANT_KPOS;
    RH_RESONANCE_SECANT_T_GE; CART_EQ; DIMINDEX_2; VEC_COMPONENT]);;

let RH_RESONANCE_SECANT_RHO_SMUL = prove
 (`!q p a (P:real^2).
        rh_resonance_params q p /\ &0 <= a
        ==> rh_resonance_secant_rho p (a % P) =
            a * rh_resonance_secant_rho p P`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[rh_resonance_secant_rho; VECTOR_MUL_COMPONENT; REAL_ABS_MUL;
    REAL_ARITH `&0 <= a ==> abs a = a`] THEN
  ASM_SMT_TAC[real_div; REAL_MUL_ASSOC; REAL_MAX_LMUL_POS]);;

let RH_RESONANCE_SECANT_RHO_EQ = prove
 (`!q p (P:real^2).
        rh_resonance_params q p /\ &0 <= P$1 /\ &0 <= P$2 /\
        P$2 <= P$1 * (rh_resonance_params_t p + &1)
        ==> rh_resonance_secant_rho p P = P$1 / &(rh_resonance_params_k p)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_resonance_secant_rho] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_RESONANCE_SECANT_T_GE) THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 <= x ==> abs x = x`] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_SMT_TAC[REAL_LE_LDIV_EQ]);;

let RH_RESONANCE_SECANT_TARGET_BAND = prove
 (`!q p (P:real^2).
        rh_resonance_params q p /\ P IN rh_resonance_secant_target q p
        ==> P$1 / &(rh_resonance_params_k p) IN rh_resonance_secant_band q p`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[rh_resonance_secant_target; IN_INTER; IN_ELIM_THM;
              rh_aperture] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_RESONANCE_SECANT_T_GE) THEN
  MP_TAC(SPEC_ALL RH_RESONANCE_SECANT_RHO_EQ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(P:real^2)$1 * &4 <= P$1 * (rh_resonance_params_t p + &1)`
    MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[]]);;

let RH_RESONANCE_SECANT_GAIN_NONNEG = prove
 (`!q p (P:real^2).
        rh_resonance_params q p ==> &0 <= rh_resonance_secant_gain q p P`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_resonance_secant_gain] THEN
  COND_CASES_TAC THEN REWRITE_TAC[REAL_LE_REFL] THEN
  REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE; RH_RESONANCE_PARAMS_C_POS;
               RH_RESONANCE_PARAMS_SIGMA_POS;
               RH_RESONANCE_SECANT_BETA_NONNEG] THEN
  UNDISCH_TAC `(P:real^2) IN rh_resonance_secant_target q p` THEN
  REWRITE_TAC[rh_resonance_secant_target; IN_INTER; IN_ELIM_THM;
              rh_aperture] THEN
  REAL_ARITH_TAC);;

let RH_RESONANCE_SECANT_WALL_NONNEG = prove
 (`!p (P:real^2). &0 <= rh_resonance_secant_wall p P`,
  REWRITE_TAC[rh_resonance_secant_wall] THEN REAL_ARITH_TAC);;

let RH_RESONANCE_SECANT_RECLAIM_NONNEG = prove
 (`!q p (P:real^2). &0 <= rh_resonance_secant_reclaim q p P`,
  REWRITE_TAC[rh_resonance_secant_reclaim] THEN REAL_ARITH_TAC);;

let RH_RESONANCE_SECANT_DEPTH_NONNEG = prove
 (`!q p (P:real^2).
        rh_resonance_params q p ==> &0 <= rh_resonance_secant_depth q p P`,
  ASM_SMT_TAC[rh_resonance_secant_depth; RH_RESONANCE_SECANT_WALL_NONNEG;
              RH_RESONANCE_SECANT_RECLAIM_NONNEG; RH_RESONANCE_SECANT_GAIN_NONNEG]);;

let RH_RESONANCE_SECANT_RECLAIM_LE = prove
 (`!q p (P:real^2).
        rh_resonance_params q p
        ==> rh_resonance_secant_reclaim q p P <=
            rh_resonance_secant_baseline q p P`,
  ASM_SMT_TAC[rh_resonance_secant_baseline; REAL_LE_MUL;
    RH_RESONANCE_SECANT_TAPER_NONNEG; RH_RESONANCE_PARAMS_C_POS;
    rh_resonance_secant_reclaim]);;

let RH_RESONANCE_SECANT_RECLAIM_POS = prove
 (`!q p (P:real^2).
        rh_resonance_params q p /\ &0 < rh_resonance_secant_reclaim q p P
        ==> &0 < P$1 /\ P IN rh_resonance_secant_shell q p /\
            rh_resonance_secant_reclaim q p P <=
            rh_resonance_params_c p * P$1 - max (P$1 - P$2) (&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_RESONANCE_SECANT_KPOS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_RESONANCE_PARAMS_C_POS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_RESONANCE_SECANT_C_LE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_RESONANCE_SECANT_T_GE) THEN
  SUBGOAL_THEN
   `&0 < rh_resonance_secant_taper q p (&0)
           ((P:real^2)$1 / &(rh_resonance_params_k p))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_resonance_secant_baseline; RH_RESONANCE_SECANT_RECLAIM_LE;
     REAL_LT_MUL_EQ];
    ALL_TAC] THEN
  MP_TAC(SPECL [`q:num`; `p:num#real`; `&0`;
                `(P:real^2)$1 / &(rh_resonance_params_k p)`]
    RH_RESONANCE_SECANT_TAPER_POS) THEN
  ASM_REWRITE_TAC[REAL_ADD_RID; REAL_SUB_RZERO] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < (P:real^2)$1` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_RDIV_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_resonance_secant_baseline q p P <= rh_resonance_params_c p * P$1`
  ASSUME_TAC THENL
   [REWRITE_TAC[rh_resonance_secant_baseline] THEN
    TRANS_TAC REAL_LE_TRANS `(rh_resonance_params_c p * &(rh_resonance_params_k p)) *
      ((P:real^2)$1 / &(rh_resonance_params_k p))` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[REAL_LE_LMUL; REAL_LE_MUL; RH_RESONANCE_PARAMS_PSI_UPPER];
      MATCH_MP_TAC REAL_EQ_IMP_LE THEN
      UNDISCH_TAC `&0 < &(rh_resonance_params_k p)` THEN
      CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `rh_resonance_params_c p * (P:real^2)$1 <= P$1` ASSUME_TAC THENL
   [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 < rh_resonance_secant_baseline q p P -
         max (max ((P:real^2)$1 - P$2)
                  (P$2 - rh_resonance_params_t p * P$1)) (&0)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_resonance_secant_reclaim];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(SPEC_ALL RH_RESONANCE_SECANT_RHO_EQ) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[rh_resonance_secant_shell; IN_ELIM_THM; IN_REAL_INTERVAL] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[rh_resonance_secant_reclaim] THEN ASM_REAL_ARITH_TAC]);;

let RH_RESONANCE_SECANT_RECLAIM_SUPPORT = prove
 (`!q p (P:real^2).
        rh_resonance_params q p /\ ~(rh_resonance_secant_reclaim q p P = &0)
        ==> P IN rh_resonance_secant_shell q p`,
  ASM_SMT_TAC[RH_RESONANCE_SECANT_RECLAIM_POS; RH_RESONANCE_SECANT_RECLAIM_NONNEG]);;

let RH_RESONANCE_SECANT_RECLAIM_ZERO = prove
 (`!q p (P:real^2).
        rh_resonance_params q p /\ P$1 <= &0
        ==> rh_resonance_secant_reclaim q p P = &0`,
  ASM_SMT_TAC[RH_RESONANCE_SECANT_RECLAIM_POS; RH_RESONANCE_SECANT_RECLAIM_NONNEG]);;

(* ------------------------------------------------------------------------- *)
(* Pointwise comparison.                                                     *)
(* ------------------------------------------------------------------------- *)

let RH_RESONANCE_SECANT_RECLAIM_GAIN_LE = prove
 (`!q p (P:real^2).
        rh_resonance_params q p
        ==> rh_resonance_secant_reclaim q p P + rh_resonance_secant_gain q p P
            <= rh_resonance_secant_major p P`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_resonance_secant_major] THEN
  MATCH_MP_TAC(REAL_ARITH `x <= y ==> x <= max z y`) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_RESONANCE_PARAMS_C_POS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_RESONANCE_PARAMS_SIGMA_POS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_RESONANCE_SECANT_SIGMA_LE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_RESONANCE_SECANT_BETA_NONNEG) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_RESONANCE_SECANT_BETA_LE) THEN
  MP_TAC(SPEC_ALL RH_RESONANCE_SECANT_RECLAIM_NONNEG) THEN DISCH_TAC THEN
  REWRITE_TAC[rh_resonance_secant_gain] THEN COND_CASES_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[rh_resonance_secant_target; IN_INTER;
                                        IN_ELIM_THM; rh_aperture]) THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `((rh_resonance_params_c p * rh_resonance_params_sigma p) *
       rh_resonance_secant_beta q p) * (P:real^2)$1 <=
      rh_resonance_params_c p * P$1`
    ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
       [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
      REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MP_TAC(SPECL [`rh_resonance_params_sigma p`; `&1`;
                    `rh_resonance_secant_beta q p`; `&1`] REAL_LE_MUL2) THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    ASM_SMT_TAC[RH_RESONANCE_SECANT_RECLAIM_POS];
    ASM_SMT_TAC[RH_RESONANCE_SECANT_RECLAIM_POS]]);;

let RH_RESONANCE_SECANT_DEFICIT_LE = prove
 (`!q p (P:real^2).
        rh_resonance_params q p
        ==> rh_resonance_secant_deficit q p P <=
            rh_resonance_secant_major p P -
            (rh_resonance_secant_reclaim q p P +
             rh_resonance_secant_gain q p P)`,
  ASM_SMT_TAC[RH_RESONANCE_SECANT_RECLAIM_GAIN_LE; rh_resonance_secant_deficit;
              rh_resonance_secant_depth; rh_resonance_secant_major]);;

(* ------------------------------------------------------------------------- *)
(* Pieces for certifying the depth.                                          *)
(* ------------------------------------------------------------------------- *)

let RH_RESONANCE_SECANT_DEPTH_WALL = prove
 (`!q p (P:real^2).
        rh_resonance_params q p /\ P$1 <= &0
        ==> rh_resonance_secant_depth q p P = rh_resonance_secant_wall p P`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[rh_resonance_secant_depth; rh_resonance_secant_gain;
    RH_RESONANCE_SECANT_RECLAIM_ZERO] THEN
  COND_CASES_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[rh_resonance_secant_target; IN_INTER;
                                      IN_ELIM_THM; rh_aperture]) THEN
  ASM_REAL_ARITH_TAC);;

let RH_RESONANCE_SECANT_WALL_ZERO = prove
 (`!q p (P:real^2).
        rh_resonance_params q p /\ &0 <= P$1
        ==> rh_resonance_secant_wall p P = &0`,
  ASM_SMT_TAC[rh_resonance_secant_wall; RH_RESONANCE_PARAMS_W_POS; REAL_LE_MUL]);;

let RH_RESONANCE_SECANT_DEPTH_BASELINE = prove
 (`!q p (P:real^2).
        rh_resonance_params q p /\ &0 <= P$1 /\
        ~(P IN rh_resonance_secant_target q p)
        ==> rh_resonance_secant_depth q p P <=
            rh_resonance_secant_baseline q p P`,
  ASM_SMT_TAC[rh_resonance_secant_depth; rh_resonance_secant_gain;
              RH_RESONANCE_SECANT_WALL_ZERO; RH_RESONANCE_SECANT_RECLAIM_LE]);;

let RH_RESONANCE_SECANT_TAPER_BAND = prove
 (`!q p (P:real^2) a.
        rh_resonance_params q p /\ P IN rh_resonance_secant_target q p /\
        &0 <= a /\ a <= rh_resonance_params_eta p
        ==> rh_resonance_secant_taper q p a
              (P$1 / &(rh_resonance_params_k p)) =
            rh_resonance_params_psi q p (P$1 / &(rh_resonance_params_k p))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC RH_RESONANCE_SECANT_TAPER_EQ THEN
  ASM_SMT_TAC[RH_RESONANCE_SECANT_TARGET_BAND; rh_resonance_secant_band;
    IN_REAL_INTERVAL]);;

let RH_RESONANCE_SECANT_DEPTH_BOOSTED = prove
 (`!q p (P:real^2).
        rh_resonance_params q p /\ P IN rh_resonance_secant_target q p
        ==> rh_resonance_secant_depth q p P <=
            ((rh_resonance_params_c p * (&1 + rh_resonance_params_sigma p)) *
             &(rh_resonance_params_k p)) *
            rh_resonance_params_psi q p (P$1 / &(rh_resonance_params_k p))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_RESONANCE_SECANT_KPOS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_RESONANCE_PARAMS_C_POS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_RESONANCE_PARAMS_SIGMA_POS) THEN
  MP_TAC(SPEC_ALL RH_RESONANCE_SECANT_TARGET_BAND) THEN
  MP_TAC(SPEC_ALL RH_RESONANCE_SECANT_BAND_SUBSET) THEN
  ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN(fun th -> DISCH_THEN(MP_TAC o MATCH_MP th))
    THEN
  REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < (P:real^2)$1` ASSUME_TAC THENL
   [UNDISCH_TAC `(P:real^2) IN rh_resonance_secant_target q p` THEN
    ASM_SIMP_TAC[rh_resonance_secant_target; IN_INTER; IN_ELIM_THM; rh_aperture];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_resonance_secant_beta q p * (P:real^2)$1 <=
    &(rh_resonance_params_k p) *
    rh_resonance_params_psi q p (P$1 / &(rh_resonance_params_k p))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `rh_resonance_secant_beta q p * (P:real^2)$1 =
      &(rh_resonance_params_k p) *
      (rh_resonance_secant_beta q p * P$1 / &(rh_resonance_params_k p))`
    SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < &(rh_resonance_params_k p)` THEN CONV_TAC REAL_FIELD;
      ASM_SMT_TAC[REAL_LE_LMUL; RH_RESONANCE_PARAMS_PSI_LOWER;
        rh_resonance_secant_beta]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_resonance_secant_gain q p P <=
    (rh_resonance_params_c p * rh_resonance_params_sigma p) *
    (&(rh_resonance_params_k p) *
     rh_resonance_params_psi q p (P$1 / &(rh_resonance_params_k p)))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[rh_resonance_secant_gain; GSYM REAL_MUL_ASSOC] THEN
    ASM_SMT_TAC[REAL_LE_LMUL];
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_RESONANCE_SECANT_TAPER_BAND; RH_RESONANCE_PARAMS_ETA_POS;
    REAL_LE_REFL; REAL_LT_IMP_LE; RH_RESONANCE_SECANT_RECLAIM_LE;
    rh_resonance_secant_baseline; rh_resonance_secant_depth;
    RH_RESONANCE_SECANT_WALL_ZERO]);;
