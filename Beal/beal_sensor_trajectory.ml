(* ========================================================================= *)
(* Sensor parameters as the spacing grows: the profiles of one sensor piece  *)
(* (a curve and a port), parametrized along a trajectory over T -> infinity, *)
(* and their analytic facts for large T.                                     *)
(*                                                                           *)
(*   a trajectory                  the type :beal_sens_trajectory =          *)
(*                                 beal_band#real#real#(num->real), the      *)
(*                                 tuple (B,h,off,top), validity             *)
(*                                 beal_sens_trajectory N z                  *)
(*   its components                beal_sens_trajectory_b z, _h z, _off z,   *)
(*                                 _top z                                    *)
(*   the conditions of validity    BEAL_SENS_TRAJECTORY_POS, _LARGE, _LAST   *)
(*   the curve of a trajectory     beal_sens_trajectory_curve z gm tt        *)
(*   the port of a trajectory      beal_sens_trajectory_port z d sg tt       *)
(*   Theorems: BEAL_SENS_TRAJECTORY_EVENTUALLY_STEP, _EVENTUALLY_NONNEG,     *)
(*   _EVENTUALLY_AFFINE, _EVENTUALLY_QUADRATIC (eventual inequalities in     *)
(*   tt), _EVENTUALLY_CURVE, _EVENTUALLY_PORT (the curve and the port are    *)
(*   eventually valid), _CURVE_LINE, _PORT_LINE, _LINE_GAP, _FULL (the lines *)
(*   and the full profile), _FULL_ZERO, _CAP_ZERO (the full profile and the  *)
(*   cap are 0 for 0 < r <= beal_band_lo B), _EVENTUALLY_CAP,                *)
(*   _EVENTUALLY_OTHER (where j is the winner at r: eventually the cap is    *)
(*   the line j of the curve, and is at most the port lines of the other     *)
(*   indices). Lemma: BEAL_SENS_EVENTUALLY_FORALL_LT (a finite conjunction   *)
(*   of eventual facts).                                                     *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - A trajectory is the tuple z = (B,h,off,top) with the validity predicate *)
(*   beal_sens_trajectory N z, the conjunction of 0 < h, N <= off and        *)
(*   top N = 0 (BEAL_SENS_TRAJECTORY_POS, _LARGE, _LAST). top is a function  *)
(*   num->real, only applied. A trajectory is built as a literal tuple       *)
(*   (BEAL_SENS_TRAJECTORY_TUPLE gives its components).                      *)
(* - The variables for gamma, sigma and T are gm, sg : num->real and tt      *)
(*   (gamma, sigma and T are HOL constants). The curve and the port of a     *)
(*   trajectory are literal tuples (BEAL_SENS_TRAJECTORY_CURVE_CLAUSES,      *)
(*   _PORT_CLAUSES give their components).                                   *)
(* - A fact for all sufficiently large T is eventually ... at_posinfinity    *)
(*   (BEAL_PROF_EVENTUALLY_AT_TOP of Beal/beal_profile_radial.ml unfolds     *)
(*   it).                                                                    *)
(* - The indices are natural numbers with j < N + 1 or k < N;                *)
(*   beal_sens_winner carries the bound on its index                         *)
(*   (Beal/beal_sensor_regions.ml).                                          *)
(* - BEAL_SENS_TRAJECTORY_CURVE_LINE, _PORT_LINE, _LINE_GAP and _FULL are    *)
(*   identities of real arithmetic that hold for every tuple z and every     *)
(*   index: they have no hypothesis beal_sens_trajectory N z or j < N + 1.   *)
(* - The other statements have the typing hypothesis beal_sens_trajectory N  *)
(*   z also where only 0 < h is used (BEAL_SENS_TRAJECTORY_EVENTUALLY_STEP,  *)
(*   _EVENTUALLY_NONNEG, _EVENTUALLY_AFFINE, _EVENTUALLY_QUADRATIC: there N  *)
(*   occurs in the hypothesis only).                                         *)
(* Inputs: Beal/beal_sensor_regions.ml (beal_sens_rate, beal_sens_lead,      *)
(* beal_sens_winner), Beal/beal_sensor_port.ml (the ports, and through it    *)
(* the curves and the radial profiles).                                      *)
(* Proofs: BEAL_SENS_TRAJECTORY_EVENTUALLY_CURVE, _EVENTUALLY_PORT,          *)
(* _EVENTUALLY_CAP and _EVENTUALLY_OTHER are finite conjunctions of eventual *)
(* affine or quadratic inequalities (BEAL_SENS_EVENTUALLY_FORALL_LT,         *)
(* EVENTUALLY_AND and the lemmas BEAL_SENS_TRAJECTORY_EVENTUALLY_NONNEG,     *)
(* _EVENTUALLY_AFFINE, _EVENTUALLY_QUADRATIC; for _EVENTUALLY_CAP also       *)
(* BEAL_SENS_CURVE_LE_LID, _LID_LE_LINE and BEAL_SENS_WINNER_LT, _GT).       *)
(* BEAL_SENS_TRAJECTORY_CAP_ZERO rests on the measurability statements of    *)
(* Beal/beal_sensor_noise_profile.ml through                                 *)
(* BEAL_SENS_CURVE_VALID_RADIAL_CAP.                                         *)
(* Arithmetic priority: real. Every index binder is annotated (j:num).       *)
(* ========================================================================= *)
(* Pruned for this repository: 28 of the 30 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_sensor_regions.ml";;
needs "Beal/beal_sensor_port.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The parameters held fixed along a trajectory.                             *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("beal_sens_trajectory",`:beal_band#real#real#(num->real)`);;

let beal_sens_trajectory_b = new_definition
 `beal_sens_trajectory_b (z:beal_sens_trajectory) = FST z`;;

let beal_sens_trajectory_h = new_definition
 `beal_sens_trajectory_h (z:beal_sens_trajectory) = FST(SND z)`;;

let beal_sens_trajectory_off = new_definition
 `beal_sens_trajectory_off (z:beal_sens_trajectory) = FST(SND(SND z))`;;

let beal_sens_trajectory_top = new_definition
 `beal_sens_trajectory_top (z:beal_sens_trajectory) = SND(SND(SND z))`;;

(* The components of a literal tuple *)
let BEAL_SENS_TRAJECTORY_TUPLE = prove
 (`!(B:beal_band) (h:real) (off:real) (top:num->real).
        beal_sens_trajectory_b (B,h,off,top) = B /\
        beal_sens_trajectory_h (B,h,off,top) = h /\
        beal_sens_trajectory_off (B,h,off,top) = off /\
        beal_sens_trajectory_top (B,h,off,top) = top`,
  REWRITE_TAC[beal_sens_trajectory_b; beal_sens_trajectory_h;
              beal_sens_trajectory_off; beal_sens_trajectory_top]);;

(* Validity: the conditions BEAL_SENS_TRAJECTORY_POS, _LARGE, _LAST *)
let beal_sens_trajectory = new_definition
 `beal_sens_trajectory (N:num) (z:beal_sens_trajectory) <=>
    &0 < beal_sens_trajectory_h z /\
    &N <= beal_sens_trajectory_off z /\
    beal_sens_trajectory_top z N = &0`;;

let BEAL_SENS_TRAJECTORY_POS = prove
 (`!(N:num) z. beal_sens_trajectory N z ==> &0 < beal_sens_trajectory_h z`,
  SIMP_TAC[beal_sens_trajectory]);;

let BEAL_SENS_TRAJECTORY_LARGE = prove
 (`!(N:num) z. beal_sens_trajectory N z ==> &N <= beal_sens_trajectory_off z`,
  SIMP_TAC[beal_sens_trajectory]);;

let BEAL_SENS_TRAJECTORY_LAST = prove
 (`!(N:num) z.
        beal_sens_trajectory N z ==> beal_sens_trajectory_top z N = &0`,
  SIMP_TAC[beal_sens_trajectory]);;

(* The curve of a trajectory: noise curve on one sector piece *)
let beal_sens_trajectory_curve = new_definition
 `beal_sens_trajectory_curve (z:beal_sens_trajectory) (gm:num->real)
                             (tt:real) =
    ((beal_sens_trajectory_h z * tt pow 2,
      beal_sens_trajectory_h z * tt pow 2 *
      beal_band_lo (beal_sens_trajectory_b z),
      (\j:num. (beal_sens_trajectory_off z - &j) *
               (beal_sens_trajectory_h z * tt) +
               beal_sens_trajectory_top z j),
      (\j:num. beal_sens_rate (beal_sens_trajectory_b z) j *
               (beal_sens_trajectory_h z * tt) + gm j)):beal_sens_curve)`;;

(* The port of a trajectory: signal parameters (common across pieces) *)
let beal_sens_trajectory_port = new_definition
 `beal_sens_trajectory_port (z:beal_sens_trajectory) (d:real)
                            (sg:num->real) (tt:real) =
    (((\j:num. (d - &j) * (beal_sens_trajectory_h z * tt)),
      (\j:num. beal_sens_rate (beal_sens_trajectory_b z) j *
               (beal_sens_trajectory_h z * tt) + sg j)):beal_sens_port)`;;

(* The components of the curve of a trajectory *)
let BEAL_SENS_TRAJECTORY_CURVE_CLAUSES = prove
 (`!z gm tt.
        beal_sens_curve_h (beal_sens_trajectory_curve z gm tt) =
        beal_sens_trajectory_h z * tt pow 2 /\
        beal_sens_curve_q (beal_sens_trajectory_curve z gm tt) =
        beal_sens_trajectory_h z * tt pow 2 *
        beal_band_lo (beal_sens_trajectory_b z) /\
        (!j:num. beal_sens_curve_level (beal_sens_trajectory_curve z gm tt) j =
                 (beal_sens_trajectory_off z - &j) *
                 (beal_sens_trajectory_h z * tt) +
                 beal_sens_trajectory_top z j) /\
        (!j:num. beal_sens_curve_slope (beal_sens_trajectory_curve z gm tt) j =
                 beal_sens_rate (beal_sens_trajectory_b z) j *
                 (beal_sens_trajectory_h z * tt) + gm j)`,
  REWRITE_TAC[beal_sens_trajectory_curve; BEAL_SENS_CURVE_TUPLE]);;

(* The components of the port of a trajectory *)
let BEAL_SENS_TRAJECTORY_PORT_CLAUSES = prove
 (`!z d sg tt.
        (!j:num. beal_sens_port_level (beal_sens_trajectory_port z d sg tt) j =
                 (d - &j) * (beal_sens_trajectory_h z * tt)) /\
        (!j:num. beal_sens_port_slope (beal_sens_trajectory_port z d sg tt) j =
                 beal_sens_rate (beal_sens_trajectory_b z) j *
                 (beal_sens_trajectory_h z * tt) + sg j)`,
  REWRITE_TAC[beal_sens_trajectory_port; BEAL_SENS_PORT_TUPLE]);;

(* ------------------------------------------------------------------------- *)
(* Eventual inequalities.                                                    *)
(* ------------------------------------------------------------------------- *)

let BEAL_SENS_TRAJECTORY_EVENTUALLY_STEP = prove
 (`!(N:num) z a b.
        beal_sens_trajectory N z /\ &0 < a
        ==> eventually (\tt. b <= a * (beal_sens_trajectory_h z * tt))
                       at_posinfinity`,
  REWRITE_TAC[beal_sens_trajectory; BEAL_PROF_EVENTUALLY_AT_TOP] THEN
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `b / (a * beal_sens_trajectory_h z)` THEN
  ASM_SMT_TAC[REAL_LT_MUL; REAL_LE_LDIV_EQ]);;

let BEAL_SENS_TRAJECTORY_EVENTUALLY_NONNEG = prove
 (`!(N:num) z a b.
        beal_sens_trajectory N z /\ &0 < a
        ==> eventually (\tt. &0 <= a * (beal_sens_trajectory_h z * tt) + b)
                       at_posinfinity`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `z:beal_sens_trajectory`; `a:real`; `--b:real`]
    BEAL_SENS_TRAJECTORY_EVENTUALLY_STEP) THEN
  ASM_SMT_TAC[EVENTUALLY_MONO]);;

let BEAL_SENS_TRAJECTORY_EVENTUALLY_AFFINE = prove
 (`!(N:num) z a a' b b'.
        beal_sens_trajectory N z /\ a < a'
        ==> eventually
              (\tt. a * (beal_sens_trajectory_h z * tt) + b <=
                    a' * (beal_sens_trajectory_h z * tt) + b')
              at_posinfinity`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `z:beal_sens_trajectory`; `a' - a:real`;
                `b - b':real`] BEAL_SENS_TRAJECTORY_EVENTUALLY_STEP) THEN
  ASM_SMT_TAC[EVENTUALLY_MONO]);;

let BEAL_SENS_TRAJECTORY_EVENTUALLY_QUADRATIC = prove
 (`!(N:num) z a b c.
        beal_sens_trajectory N z /\ &0 < a
        ==> eventually
              (\tt. b * (beal_sens_trajectory_h z * tt) + c <=
                    a * (beal_sens_trajectory_h z * tt pow 2))
              at_posinfinity`,
  REWRITE_TAC[beal_sens_trajectory; BEAL_PROF_EVENTUALLY_AT_TOP] THEN
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `max (max c (&0) / beal_sens_trajectory_h z) ((b + &1) / a)` THEN
  X_GEN_TAC `tt:real` THEN REWRITE_TAC[REAL_MAX_LE] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`b + &1`; `tt * a`; `tt * beal_sens_trajectory_h z`]
    REAL_LE_RMUL) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

(* A finite conjunction of eventual facts, over an initial segment of the    *)
(* naturals                                                                  *)
let BEAL_SENS_EVENTUALLY_FORALL_LT = prove
 (`!(net:(A)net) (P:num->A->bool) (n:num).
        (!j. j < n ==> eventually (P j) net)
        ==> eventually (\x. !j. j < n ==> P j x) net`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[LT; EVENTUALLY_TRUE; TAUT `(a \/ b ==> c) <=> (a ==> c) /\ (b ==>
    c)`; FORALL_AND_THM; FORALL_UNWIND_THM2; EVENTUALLY_AND] THEN
  ASM_SIMP_TAC[ETA_AX]);;

let BEAL_SENS_TRAJECTORY_EVENTUALLY_CURVE = prove
 (`!(N:num) z gm.
        beal_sens_trajectory N z
        ==> eventually
              (\tt. beal_sens_curve_valid N
                      (beal_sens_trajectory_curve z gm tt))
              at_posinfinity`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_sens_curve_valid; BEAL_SENS_TRAJECTORY_CURVE_CLAUSES;
    EVENTUALLY_AND] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[BEAL_PROF_EVENTUALLY_AT_TOP] THEN EXISTS_TAC `&1` THEN
    ASM_SMT_TAC[REAL_LT_MUL; BEAL_SENS_TRAJECTORY_POS; BEAL_BAND_POS];
    MATCH_MP_TAC BEAL_SENS_EVENTUALLY_FORALL_LT THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    ASM_CASES_TAC `j = N:num` THENL
     [ASM_SMT_TAC[BEAL_PROF_EVENTUALLY_AT_TOP; BEAL_SENS_TRAJECTORY_LAST;
        REAL_LE_MUL; BEAL_SENS_TRAJECTORY_LARGE; BEAL_SENS_TRAJECTORY_POS];
      MATCH_MP_TAC BEAL_SENS_TRAJECTORY_EVENTUALLY_NONNEG THEN
      EXISTS_TAC `N:num` THEN ASM_SMT_TAC[BEAL_SENS_TRAJECTORY_LARGE]];
    MATCH_MP_TAC BEAL_SENS_EVENTUALLY_FORALL_LT THEN
    ASM_SMT_TAC[BEAL_SENS_TRAJECTORY_EVENTUALLY_NONNEG; BEAL_SENS_RATE_POS]]);;

let BEAL_SENS_TRAJECTORY_EVENTUALLY_PORT = prove
 (`!(N:num) z d sg.
        beal_sens_trajectory N z /\ beal_sens_trajectory_off z <= d
        ==> eventually
              (\tt. beal_sens_port_valid N
                      (beal_sens_trajectory_port z d sg tt))
              at_posinfinity`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_sens_port_valid; BEAL_SENS_TRAJECTORY_PORT_CLAUSES;
    EVENTUALLY_AND] THEN CONJ_TAC THEN
  MATCH_MP_TAC BEAL_SENS_EVENTUALLY_FORALL_LT THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN REWRITE_TAC[] THENL
   [ASM_SMT_TAC[BEAL_PROF_EVENTUALLY_AT_TOP; REAL_LE_MUL;
      BEAL_SENS_TRAJECTORY_LARGE; BEAL_SENS_TRAJECTORY_POS];
    ASM_SIMP_TAC[BEAL_SENS_TRAJECTORY_EVENTUALLY_NONNEG;
      BEAL_SENS_RATE_POS]]);;

(* ------------------------------------------------------------------------- *)
(* The lines and the full profile along a trajectory.                        *)
(* ------------------------------------------------------------------------- *)

(* The lines of the curve (an identity; for every z and j) *)
let BEAL_SENS_TRAJECTORY_CURVE_LINE = prove
 (`!z gm tt (j:num) r.
        beal_sens_curve_line (beal_sens_trajectory_curve z gm tt) j r =
        (beal_sens_trajectory_off z +
         beal_sens_lead (beal_sens_trajectory_b z) j r) *
        (beal_sens_trajectory_h z * tt) +
        (beal_sens_trajectory_top z j + gm j / r)`,
  ASM_SMT_TAC[beal_sens_curve_line; BEAL_SENS_TRAJECTORY_CURVE_CLAUSES;
    beal_sens_lead; real_div]);;

(* The lines of the port (an identity; for every z and j) *)
let BEAL_SENS_TRAJECTORY_PORT_LINE = prove
 (`!z sg d tt (j:num) r.
        beal_sens_port_line (beal_sens_trajectory_port z d sg tt) j r =
        (d + beal_sens_lead (beal_sens_trajectory_b z) j r) *
        (beal_sens_trajectory_h z * tt) + sg j / r`,
  ASM_SMT_TAC[beal_sens_port_line; BEAL_SENS_TRAJECTORY_PORT_CLAUSES;
    beal_sens_lead; real_div]);;

(* The gap between the two lines (an identity) *)
let BEAL_SENS_TRAJECTORY_LINE_GAP = prove
 (`!z gm sg d tt (j:num) r.
        beal_sens_curve_line (beal_sens_trajectory_curve z gm tt) j r -
        beal_sens_port_line (beal_sens_trajectory_port z d sg tt) j r =
        (beal_sens_trajectory_top z j + (gm j - sg j) / r) -
        (d - beal_sens_trajectory_off z) * (beal_sens_trajectory_h z * tt)`,
  ASM_SMT_TAC[BEAL_SENS_TRAJECTORY_CURVE_LINE;
    BEAL_SENS_TRAJECTORY_PORT_LINE]);;

(* The full profile (an identity; for every z) *)
let BEAL_SENS_TRAJECTORY_FULL = prove
 (`!z gm tt r.
        beal_sens_curve_full (beal_sens_trajectory_curve z gm tt) r =
        max (&0)
            ((&1 - beal_band_lo (beal_sens_trajectory_b z) / r) *
             (beal_sens_trajectory_h z * tt pow 2))`,
  ASM_SMT_TAC[beal_sens_curve_full; BEAL_SENS_TRAJECTORY_CURVE_CLAUSES;
    real_div]);;

let BEAL_SENS_TRAJECTORY_FULL_ZERO = prove
 (`!(N:num) z gm tt r.
        beal_sens_trajectory N z /\ &0 < r /\
        r <= beal_band_lo (beal_sens_trajectory_b z)
        ==> beal_sens_curve_full (beal_sens_trajectory_curve z gm tt) r = &0`,
  REWRITE_TAC[beal_sens_trajectory] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[BEAL_SENS_TRAJECTORY_FULL] THEN
  MATCH_MP_TAC(REAL_ARITH `&0 <= (--a) * b ==> max (&0) (a * b) = &0`) THEN
  MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_ARITH `&0 <= --(&1 - x) <=> &1 <= x`;
      REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC;
    ASM_SIMP_TAC[REAL_LE_MUL; REAL_LT_IMP_LE; REAL_LE_POW_2]]);;

let BEAL_SENS_TRAJECTORY_CAP_ZERO = prove
 (`!(N:num) z gm tt r.
        beal_sens_trajectory N z /\
        beal_sens_curve_valid N (beal_sens_trajectory_curve z gm tt) /\
        &0 < r /\ r <= beal_band_lo (beal_sens_trajectory_b z)
        ==> beal_sens_curve_cap N (beal_sens_trajectory_curve z gm tt) r =
            &0`,
  ASM_SMT_TAC[BEAL_SENS_CURVE_CAP_LE_FULL; BEAL_PROF_RADIAL_LE;
    BEAL_SENS_CURVE_VALID_RADIAL_CAP; BEAL_SENS_TRAJECTORY_FULL_ZERO]);;

let BEAL_SENS_TRAJECTORY_EVENTUALLY_CAP = prove
 (`!(N:num) z gm (j:num) r.
        beal_sens_trajectory N z /\
        beal_sens_winner N (beal_sens_trajectory_b z) j r
        ==> eventually
              (\tt. beal_sens_curve_cap N
                      (beal_sens_trajectory_curve z gm tt) r =
                    beal_sens_curve_line
                      (beal_sens_trajectory_curve z gm tt) j r)
              at_posinfinity`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `eventually
     (\tt. (!k:num. k < N + 1
                    ==> beal_sens_curve_line
                          (beal_sens_trajectory_curve z gm tt) j r <=
                        beal_sens_curve_line
                          (beal_sens_trajectory_curve z gm tt) k r) /\
           beal_sens_curve_line (beal_sens_trajectory_curve z gm tt) j r <=
           beal_sens_curve_full (beal_sens_trajectory_curve z gm tt) r)
     at_posinfinity`
  MP_TAC THENL
   [REWRITE_TAC[EVENTUALLY_AND] THEN CONJ_TAC THENL
     [MATCH_MP_TAC BEAL_SENS_EVENTUALLY_FORALL_LT THEN
      X_GEN_TAC `k:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      ASM_CASES_TAC `k = j:num` THENL
       [ASM_REWRITE_TAC[REAL_LE_REFL; EVENTUALLY_TRUE]; ALL_TAC] THEN
      ASM_SIMP_TAC[BEAL_SENS_TRAJECTORY_CURVE_LINE;
        BEAL_SENS_TRAJECTORY_EVENTUALLY_AFFINE; REAL_LT_LADD;
        BEAL_SENS_WINNER_LT];
      REWRITE_TAC[BEAL_SENS_TRAJECTORY_CURVE_LINE;
                  BEAL_SENS_TRAJECTORY_FULL] THEN
      MP_TAC(SPECL
       [`N:num`; `z:beal_sens_trajectory`;
        `&1 - beal_band_lo (beal_sens_trajectory_b z) / r`;
        `beal_sens_trajectory_off z +
         beal_sens_lead (beal_sens_trajectory_b z) j r`;
        `beal_sens_trajectory_top z j + (gm:num->real) j / r`]
        BEAL_SENS_TRAJECTORY_EVENTUALLY_QUADRATIC) THEN
      ASM_SMT_TAC[REAL_SUB_LT; BEAL_SENS_WINNER_GT; BEAL_BAND_POS;
        REAL_LT_LDIV_EQ; EVENTUALLY_MONO]];
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
    X_GEN_TAC `tt:real` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
    REWRITE_TAC[beal_sens_curve_cap] THEN
    MP_TAC(SPECL [`N:num`; `beal_sens_trajectory_curve z gm tt`; `r:real`;
                  `j:num`] BEAL_SENS_CURVE_LID_LE_LINE) THEN
    ASM_SMT_TAC[BEAL_SENS_CURVE_LE_LID; BEAL_SENS_WINNER_INDEX]]);;

(* The other indices k < N: eventually the cap is below their port lines *)
let BEAL_SENS_TRAJECTORY_EVENTUALLY_OTHER = prove
 (`!(N:num) z gm sg (j:num) r.
        beal_sens_trajectory N z /\
        beal_sens_winner N (beal_sens_trajectory_b z) j r
        ==> eventually
              (\tt. !k:num.
                      k < N /\ ~(k = j)
                      ==> beal_sens_curve_cap N
                            (beal_sens_trajectory_curve z gm tt) r <=
                          beal_sens_port_line
                            (beal_sens_trajectory_port z
                               (beal_sens_trajectory_off z) sg tt) k r)
              at_posinfinity`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC BEAL_SENS_EVENTUALLY_FORALL_LT THEN
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  ASM_CASES_TAC `k = j:num` THEN ASM_REWRITE_TAC[EVENTUALLY_TRUE] THEN
  MP_TAC(SPECL
   [`N:num`; `z:beal_sens_trajectory`;
    `beal_sens_trajectory_off z +
     beal_sens_lead (beal_sens_trajectory_b z) j r`;
    `beal_sens_trajectory_off z +
     beal_sens_lead (beal_sens_trajectory_b z) k r`;
    `beal_sens_trajectory_top z j + (gm:num->real) j / r`;
    `(sg:num->real) k / r`] BEAL_SENS_TRAJECTORY_EVENTUALLY_AFFINE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_SENS_WINNER_LT];
    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `tt:real` THEN REWRITE_TAC[GSYM BEAL_SENS_TRAJECTORY_CURVE_LINE;
    GSYM BEAL_SENS_TRAJECTORY_PORT_LINE] THEN
  ASM_SMT_TAC[BEAL_SENS_CURVE_CAP_LE_LINE;
    BEAL_SENS_WINNER_INDEX]);;

type_invention_error := false;;
