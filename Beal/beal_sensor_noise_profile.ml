(* ========================================================================= *)
(* Profiles for peeling the sensor noise: how far above a floor the input    *)
(* must be to hear a profile (listen), the elementary facts on the full      *)
(* profile, the lid, the cap and the residual of a curve, a measurable pivot *)
(* (the active noise index, ties broken), and the partition of the full      *)
(* profile by the pivot (pay, comp).                                         *)
(*                                                                           *)
(*   beal_sens_listen a d f r        how far above the floor a the input     *)
(*                                   must be to hear the profile f on an     *)
(*                                   output after scaling of valuation d     *)
(*   beal_sens_curve_pivot N c r : num   the pivot                           *)
(*   beal_sens_curve_pay N c j r     the profile where the slot j pays       *)
(*   beal_sens_curve_comp N c j r    the complementary profile               *)
(*                                                                           *)
(* Theorems.                                                                 *)
(* - Listening: BEAL_SENS_LISTEN_EQ_ZERO, BEAL_SENS_RADIAL_LISTEN.           *)
(* - The profiles of a curve: BEAL_SENS_CURVE_FULL_NONNEG, _LID_LE_LINE,     *)
(*   _CAP_LE_FULL, _CAP_LE_LID, _CAP_LE_LINE, _LISTEN_CAP, _RESID_EQ,        *)
(*   _RESID_NONNEG, _MEASURABLE_FULL, _MEASURABLE_LINE, _MEASURABLE_LID,     *)
(*   _MEASURABLE_CAP, _MEASURABLE_RESID, _LE_LID, _PIVOT_AUX, _LID_EQ,       *)
(*   _MEASURABLE_PIVOT, _PAY_LE_FULL, _PAY_LE_COMP, _MAX_PAY_COMP.           *)
(* - Valid curves: BEAL_SENS_CURVE_VALID_LINE_NONNEG, _LID_NONNEG,           *)
(*   _RADIAL_FULL, _RADIAL_CAP, _RADIAL_RESID, _LISTEN_FULL (listening to    *)
(*   the full profile gives another hinge), _RADIAL_PAY, _RADIAL_COMP,       *)
(*   _SUM_SAVINGS (the total savings when we withhold, for each noise, the   *)
(*   part where that noise pays).                                            *)
(* - BEAL_SENS_CURVE_LID_INF (the lid is the least of the N + 1 lines: the   *)
(*   unfolding of the definition by inf) and BEAL_SENS_CURVE_PIVOT_LT.       *)
(* - Lemmas: BEAL_SENS_MEASURABLE_SET_EQ, _MEASURABLE_SET_LE (the sets where *)
(*   two measurable functions agree, where one is below the other),          *)
(*   _MEASURABLE_SET_FORALL_LT (a finite intersection over the numbers below *)
(*   n), BEAL_SENS_LISTEN_MEASURABLE, BEAL_SENS_CURVE_PIVOT_EQ.              *)
(*                                                                           *)
(* Encoding (that of Beal/beal_sensor_curve.ml: a curve is a tuple, an index *)
(* is j:num with j < N + 1, N is the first argument).                        *)
(* - Radial is beal_prof_radial (&0) f; measurable is                        *)
(*   f real_measurable_on (:real) (Lebesgue measurable, as in                *)
(*   Beal/beal_profile_radial.ml).                                           *)
(* - The pivot is the residue modulo N + 1 of the least n with               *)
(*   lid r = line (n mod (N+1)) r, written with the binder minimal and MOD.  *)
(*   The theorems about it are BEAL_SENS_CURVE_PIVOT_LT (the pivot is below  *)
(*   N + 1), _LID_EQ and _MEASURABLE_PIVOT.                                  *)
(* - That the pivot is measurable says that every fibre is measurable:       *)
(*   real_lebesgue_measurable {r | beal_sens_curve_pivot N c r = j} for      *)
(*   every j.                                                                *)
(* - The sum over the indices in BEAL_SENS_CURVE_VALID_SUM_SAVINGS is        *)
(*   sum {j | j < N + 1}.                                                    *)
(* - Statements in which N does not occur, or which hold for every j:num,    *)
(*   have no bound on j: BEAL_SENS_CURVE_MEASURABLE_LINE, _PAY_LE_FULL,      *)
(*   _PAY_LE_COMP, _MAX_PAY_COMP and _MEASURABLE_PIVOT, _VALID_RADIAL_PAY,   *)
(*   _VALID_RADIAL_COMP (for j >= N + 1 the fibre is empty, pay is 0 and     *)
(*   comp is the full profile, by _PIVOT_LT).                                *)
(* Inputs: Beal/beal_sensor_curve.ml; Beal/beal_profile_radial.ml            *)
(* (beal_prof_radial, BEAL_PROF_RADIAL_HINGE, _OF_LE, _LE).                  *)
(* Proofs. The measurability statements: full, line, cap, resid by           *)
(* REAL_MEASURABLE_ON_MAX, _MIN, _ADD, _SUB and BEAL_PROF_MEASURABLE_DIV;    *)
(* the lid by induction on N (INF_INSERT_FINITE: the lid of N + 2 lines is   *)
(* the minimum of the last line and the lid of the first N + 1); the pivot   *)
(* through BEAL_SENS_CURVE_PIVOT_EQ (the pivot is j iff j < N + 1, line j    *)
(* attains the lid and no earlier line does), so that a fibre is a finite    *)
(* Boolean combination of the sets where the lid equals a line.              *)
(* BEAL_SENS_RADIAL_LISTEN, BEAL_SENS_CURVE_VALID_RADIAL_PAY, _RADIAL_COMP   *)
(* by BEAL_PROF_RADIAL_OF_LE.                                                *)
(* Arithmetic priority: real. Every index binder is annotated (j:num).       *)
(* ========================================================================= *)
(* Pruned for this repository: 42 of the 47 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_sensor_curve.ml";;
needs "Beal/beal_profile_radial.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Listening.                                                                *)
(* ------------------------------------------------------------------------- *)

(* How far above floor a we need the input, to hear the profile f on an      *)
(* output after scaling of valuation d                                       *)
let beal_sens_listen = new_definition
 `beal_sens_listen (a:real) (d:real) (f:real->real) (r:real) =
    max (&0) (f r - (a + d / r))`;;

let BEAL_SENS_LISTEN_EQ_ZERO = prove
 (`!a d f r. beal_sens_listen a d f r = &0 <=> f r <= a + d / r`,
  REWRITE_TAC[beal_sens_listen] THEN REAL_ARITH_TAC);;

(* Support: the sets where two measurable functions agree, where one is      *)
(* below the other, and a finite intersection indexed by the numbers below   *)
(* n.                                                                        *)
let BEAL_SENS_MEASURABLE_SET_EQ = prove
 (`!f g. f real_measurable_on (:real) /\ g real_measurable_on (:real)
         ==> real_lebesgue_measurable {r | f r = g r}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\r:real. (f:real->real) r - g r`; `{&0}`]
    REAL_LEBESGUE_MEASURABLE_PREIMAGE_CLOSED) THEN
  ASM_SIMP_TAC[REAL_MEASURABLE_ON_SUB; REAL_CLOSED_SING; IN_SING;
               REAL_SUB_0]);;

let BEAL_SENS_MEASURABLE_SET_LE = prove
 (`!f g. f real_measurable_on (:real) /\ g real_measurable_on (:real)
         ==> real_lebesgue_measurable {r | f r <= g r}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `\r:real. (f:real->real) r - g r`
    REAL_MEASURABLE_ON_PREIMAGE_HALFSPACE_LE) THEN
  ASM_SIMP_TAC[REAL_MEASURABLE_ON_SUB] THEN
  DISCH_THEN(MP_TAC o SPEC `&0`) THEN
  REWRITE_TAC[REAL_ARITH `a - b <= &0 <=> a <= b`]);;

let BEAL_SENS_MEASURABLE_SET_FORALL_LT = prove
 (`!(Q:num->real->bool).
        (!k. real_lebesgue_measurable {r | Q k r})
        ==> !n. real_lebesgue_measurable {r | !k. k < n ==> Q k r}`,
  GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[LT; SET_RULE `{r | T} = (:real)`;
                REAL_LEBESGUE_MEASURABLE_UNIV];
    SUBGOAL_THEN
     `{r:real | !k:num. k < SUC n ==> Q k r} =
      {r | !k. k < n ==> Q k r} INTER {r | Q n r}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; LT] THEN MESON_TAC[];
      MATCH_MP_TAC REAL_LEBESGUE_MEASURABLE_INTER THEN ASM_REWRITE_TAC[]]]);;

(* The measurability part of BEAL_SENS_RADIAL_LISTEN *)
let BEAL_SENS_LISTEN_MEASURABLE = prove
 (`!a d f. f real_measurable_on (:real)
           ==> beal_sens_listen a d f real_measurable_on (:real)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_sens_listen a d f = (\r. max (&0) (f r - (a + d / r)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; beal_sens_listen]; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_MEASURABLE_ON_MAX; REAL_MEASURABLE_ON_CONST;
    REAL_MEASURABLE_ON_SUB; REAL_MEASURABLE_ON_ADD; BEAL_PROF_MEASURABLE_DIV]);;

let BEAL_SENS_RADIAL_LISTEN = prove
 (`!a d f.
        &0 <= a /\ &0 <= d /\ beal_prof_radial (&0) f
        ==> beal_prof_radial (&0) (beal_sens_listen a d f)`,
  ASM_SMT_TAC[BEAL_PROF_RADIAL_OF_LE; BEAL_SENS_LISTEN_MEASURABLE;
    BEAL_PROF_RADIAL_MEASURABLE; BEAL_PROF_RADIAL_LE; beal_sens_listen;
    REAL_LE_DIV]);;

(* ------------------------------------------------------------------------- *)
(* The profiles of a curve.                                                  *)
(* ------------------------------------------------------------------------- *)

(* The lid is the least of the N + 1 lines (the unfolding of the definition  *)
(* by inf)                                                                   *)
let BEAL_SENS_CURVE_LID_INF = prove
 (`!(N:num) c r.
        (?j:num. j < N + 1 /\
                 beal_sens_curve_lid N c r = beal_sens_curve_line c j r) /\
        (!j:num. j < N + 1
                 ==> beal_sens_curve_lid N c r <= beal_sens_curve_line c j r)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_sens_curve_lid] THEN
  MP_TAC(ISPEC `{beal_sens_curve_line c j r | j | j < N + 1}` INF_FINITE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [ONCE_REWRITE_TAC[SIMPLE_IMAGE_GEN] THEN
      SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT];
      ASM_SMT_TAC[MEMBER_NOT_EMPTY]];
    ASM_SMT_TAC[]]);;

let BEAL_SENS_CURVE_FULL_NONNEG = prove
 (`!c r. &0 <= beal_sens_curve_full c r`,
  REWRITE_TAC[beal_sens_curve_full] THEN REAL_ARITH_TAC);;

let BEAL_SENS_CURVE_LID_LE_LINE = prove
 (`!(N:num) c r (j:num).
        j < N + 1
        ==> beal_sens_curve_lid N c r <= beal_sens_curve_line c j r`,
  MESON_TAC[BEAL_SENS_CURVE_LID_INF]);;

let BEAL_SENS_CURVE_CAP_LE_FULL = prove
 (`!(N:num) c r. beal_sens_curve_cap N c r <= beal_sens_curve_full c r`,
  REWRITE_TAC[beal_sens_curve_cap] THEN REAL_ARITH_TAC);;

let BEAL_SENS_CURVE_CAP_LE_LID = prove
 (`!(N:num) c r. beal_sens_curve_cap N c r <= beal_sens_curve_lid N c r`,
  REWRITE_TAC[beal_sens_curve_cap] THEN REAL_ARITH_TAC);;

let BEAL_SENS_CURVE_CAP_LE_LINE = prove
 (`!(N:num) c r (j:num).
        j < N + 1
        ==> beal_sens_curve_cap N c r <= beal_sens_curve_line c j r`,
  ASM_SMT_TAC[BEAL_SENS_CURVE_CAP_LE_LID;
    BEAL_SENS_CURVE_LID_LE_LINE]);;

let BEAL_SENS_CURVE_LISTEN_CAP = prove
 (`!(N:num) c r (j:num).
        j < N + 1
        ==> beal_sens_listen (beal_sens_curve_level c j)
                             (beal_sens_curve_slope c j)
                             (beal_sens_curve_cap N c) r = &0`,
  SIMP_TAC[BEAL_SENS_LISTEN_EQ_ZERO; GSYM beal_sens_curve_line;
           BEAL_SENS_CURVE_CAP_LE_LINE]);;

let BEAL_SENS_CURVE_RESID_EQ = prove
 (`!(N:num) c r.
        beal_sens_curve_resid N c r =
        max (&0) (beal_sens_curve_full c r - beal_sens_curve_lid N c r)`,
  REWRITE_TAC[beal_sens_curve_resid; beal_sens_curve_cap] THEN
  REAL_ARITH_TAC);;

let BEAL_SENS_CURVE_RESID_NONNEG = prove
 (`!(N:num) c r. &0 <= beal_sens_curve_resid N c r`,
  REWRITE_TAC[beal_sens_curve_resid; beal_sens_curve_cap] THEN
  REAL_ARITH_TAC);;

let BEAL_SENS_CURVE_MEASURABLE_FULL = prove
 (`!c. beal_sens_curve_full c real_measurable_on (:real)`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `beal_sens_curve_full c =
    (\r. max (&0) (beal_sens_curve_h c - beal_sens_curve_q c / r))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; beal_sens_curve_full]; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_MEASURABLE_ON_MAX; REAL_MEASURABLE_ON_CONST;
    REAL_MEASURABLE_ON_SUB; BEAL_PROF_MEASURABLE_DIV]);;

(* For every j *)
let BEAL_SENS_CURVE_MEASURABLE_LINE = prove
 (`!c (j:num). beal_sens_curve_line c j real_measurable_on (:real)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `beal_sens_curve_line c j =
    (\r. beal_sens_curve_level c j + beal_sens_curve_slope c j / r)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; beal_sens_curve_line]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_MEASURABLE_ON_ADD THEN
  REWRITE_TAC[REAL_MEASURABLE_ON_CONST; BEAL_PROF_MEASURABLE_DIV]);;

let BEAL_SENS_CURVE_MEASURABLE_LID = prove
 (`!(N:num) c. beal_sens_curve_lid N c real_measurable_on (:real)`,
  GEN_REWRITE_TAC I [SWAP_FORALL_THM] THEN GEN_TAC THEN INDUCT_TAC THENL
   [SUBGOAL_THEN `beal_sens_curve_lid 0 c = beal_sens_curve_line c 0`
     (fun th -> REWRITE_TAC[th; BEAL_SENS_CURVE_MEASURABLE_LINE]) THEN
    REWRITE_TAC[FUN_EQ_THM; beal_sens_curve_lid; ADD_CLAUSES] THEN
    X_GEN_TAC `r:real` THEN
    SUBGOAL_THEN
     `{beal_sens_curve_line c j r | j | j < 1} = {beal_sens_curve_line c 0 r}`
     (fun th -> REWRITE_TAC[th; INF_SING]) THEN
    ASM_SMT_TAC[];
    SUBGOAL_THEN
     `beal_sens_curve_lid (SUC N) c =
      (\r. min (beal_sens_curve_line c (N + 1) r) (beal_sens_curve_lid N c r))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; beal_sens_curve_lid] THEN X_GEN_TAC `r:real` THEN
      SUBGOAL_THEN
       `{beal_sens_curve_line c j r | j | j < SUC N + 1} =
        beal_sens_curve_line c (N + 1) r INSERT
        {beal_sens_curve_line c j r | j | j < N + 1}`
      SUBST1_TAC THENL
       [ASM_SMT_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `FINITE {beal_sens_curve_line c j r | j | j < N + 1} /\
        ~({beal_sens_curve_line c j r | j | j < N + 1} = {})`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [ONCE_REWRITE_TAC[SIMPLE_IMAGE_GEN] THEN
          SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT];
          ASM_SMT_TAC[MEMBER_NOT_EMPTY]];
        ASM_SIMP_TAC[INF_INSERT_FINITE]];
      MATCH_MP_TAC REAL_MEASURABLE_ON_MIN THEN
      ASM_REWRITE_TAC[ETA_AX; BEAL_SENS_CURVE_MEASURABLE_LINE]]]);;

let BEAL_SENS_CURVE_MEASURABLE_CAP = prove
 (`!(N:num) c. beal_sens_curve_cap N c real_measurable_on (:real)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `beal_sens_curve_cap N c =
    (\r. min (beal_sens_curve_full c r) (beal_sens_curve_lid N c r))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; beal_sens_curve_cap]; ALL_TAC] THEN
  ASM_SMT_TAC[REAL_MEASURABLE_ON_MIN; BEAL_SENS_CURVE_MEASURABLE_FULL;
    BEAL_SENS_CURVE_MEASURABLE_LID]);;

let BEAL_SENS_CURVE_MEASURABLE_RESID = prove
 (`!(N:num) c. beal_sens_curve_resid N c real_measurable_on (:real)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `beal_sens_curve_resid N c =
    (\r. beal_sens_curve_full c r - beal_sens_curve_cap N c r)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; beal_sens_curve_resid]; ALL_TAC] THEN
  ASM_SMT_TAC[REAL_MEASURABLE_ON_SUB; BEAL_SENS_CURVE_MEASURABLE_FULL;
    BEAL_SENS_CURVE_MEASURABLE_CAP]);;

let BEAL_SENS_CURVE_LE_LID = prove
 (`!(N:num) c r y.
        (!j:num. j < N + 1 ==> y <= beal_sens_curve_line c j r)
        ==> y <= beal_sens_curve_lid N c r`,
  MESON_TAC[BEAL_SENS_CURVE_LID_INF]);;

let BEAL_SENS_CURVE_PIVOT_AUX = prove
 (`!(N:num) c r.
        ?n:num. beal_sens_curve_lid N c r =
                beal_sens_curve_line c (n MOD (N + 1)) r`,
  ASM_SMT_TAC[BEAL_SENS_CURVE_LID_INF; MOD_LT]);;

(* A measurable pivot *)
let beal_sens_curve_pivot = new_definition
 `beal_sens_curve_pivot (N:num) (c:beal_sens_curve) (r:real) =
    (minimal n. beal_sens_curve_lid N c r =
                beal_sens_curve_line c (n MOD (N + 1)) r) MOD (N + 1)`;;

(* The pivot is an index: it is below N + 1 *)
let BEAL_SENS_CURVE_PIVOT_LT = prove
 (`!(N:num) c r. beal_sens_curve_pivot N c r < N + 1`,
  REWRITE_TAC[beal_sens_curve_pivot; MOD_LT_EQ] THEN ARITH_TAC);;

let BEAL_SENS_CURVE_LID_EQ = prove
 (`!(N:num) c r.
        beal_sens_curve_lid N c r =
        beal_sens_curve_line c (beal_sens_curve_pivot N c r) r`,
  ASM_SMT_TAC[beal_sens_curve_pivot; BEAL_SENS_CURVE_PIVOT_AUX; MINIMAL]);;

(* The pivot is the least index of a line that attains the lid (the          *)
(* unfolding of the definition by minimal and MOD)                           *)
let BEAL_SENS_CURVE_PIVOT_EQ = prove
 (`!(N:num) c r (j:num).
        beal_sens_curve_pivot N c r = j <=>
        j < N + 1 /\
        beal_sens_curve_lid N c r = beal_sens_curve_line c j r /\
        (!k:num. k < j
                 ==> ~(beal_sens_curve_lid N c r = beal_sens_curve_line c k r))`,
  ASM_SMT_TAC[beal_sens_curve_pivot; MOD_LT; BEAL_SENS_CURVE_LID_INF; MINIMAL]);;

(* Every fibre of the pivot is measurable *)
let BEAL_SENS_CURVE_MEASURABLE_PIVOT = prove
 (`!(N:num) c (j:num).
        real_lebesgue_measurable {r | beal_sens_curve_pivot N c r = j}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BEAL_SENS_CURVE_PIVOT_EQ] THEN
  ASM_CASES_TAC `j < N + 1` THEN
  ASM_REWRITE_TAC[EMPTY_GSPEC; REAL_LEBESGUE_MEASURABLE_EMPTY] THEN
  REWRITE_TAC[SET_RULE
   `{r:real | A r /\ B r} = {r | A r} INTER {r | B r}`] THEN
  MATCH_MP_TAC REAL_LEBESGUE_MEASURABLE_INTER THEN CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_SENS_MEASURABLE_SET_EQ; BEAL_SENS_CURVE_MEASURABLE_LID;
     BEAL_SENS_CURVE_MEASURABLE_LINE];
    MP_TAC(ISPEC
     `\(k:num) r. ~(beal_sens_curve_lid N c r = beal_sens_curve_line c k r)`
     BEAL_SENS_MEASURABLE_SET_FORALL_LT) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [X_GEN_TAC `k:num` THEN
      REWRITE_TAC[SET_RULE `{r | ~A r} = (:real) DIFF {r | A r}`;
                  REAL_LEBESGUE_MEASURABLE_COMPL] THEN
      ASM_SMT_TAC[BEAL_SENS_MEASURABLE_SET_EQ; BEAL_SENS_CURVE_MEASURABLE_LID;
        BEAL_SENS_CURVE_MEASURABLE_LINE];
      DISCH_THEN(ACCEPT_TAC o SPEC `j:num`)]]);;

(* The profile where the indicated slot pays *)
let beal_sens_curve_pay = new_definition
 `beal_sens_curve_pay (N:num) (c:beal_sens_curve) (j:num) (r:real) =
    if beal_sens_curve_pivot N c r = j then beal_sens_curve_full c r else &0`;;

(* The complementary profile *)
let beal_sens_curve_comp = new_definition
 `beal_sens_curve_comp (N:num) (c:beal_sens_curve) (j:num) (r:real) =
    if beal_sens_curve_pivot N c r = j then &0 else beal_sens_curve_full c r`;;

(* For every j *)
let BEAL_SENS_CURVE_PAY_LE_FULL = prove
 (`!(N:num) c (j:num) r.
        beal_sens_curve_pay N c j r <= beal_sens_curve_full c r`,
  ASM_SMT_TAC[beal_sens_curve_pay; BEAL_SENS_CURVE_FULL_NONNEG]);;

(* For every j, k *)
let BEAL_SENS_CURVE_PAY_LE_COMP = prove
 (`!(N:num) c (j:num) (k:num) r.
        ~(j = k)
        ==> beal_sens_curve_pay N c j r <= beal_sens_curve_comp N c k r`,
  ASM_SMT_TAC[beal_sens_curve_pay; beal_sens_curve_comp;
    BEAL_SENS_CURVE_FULL_NONNEG]);;

(* For every j *)
let BEAL_SENS_CURVE_MAX_PAY_COMP = prove
 (`!(N:num) c (j:num) r.
        max (beal_sens_curve_pay N c j r) (beal_sens_curve_comp N c j r) =
        beal_sens_curve_full c r`,
  ASM_SMT_TAC[beal_sens_curve_pay; beal_sens_curve_comp;
    BEAL_SENS_CURVE_FULL_NONNEG]);;

(* ------------------------------------------------------------------------- *)
(* Valid curves.                                                             *)
(* ------------------------------------------------------------------------- *)

let BEAL_SENS_CURVE_VALID_LINE_NONNEG = prove
 (`!(N:num) c r (j:num).
        beal_sens_curve_valid N c /\ &0 < r /\ j < N + 1
        ==> &0 <= beal_sens_curve_line c j r`,
  ASM_SMT_TAC[beal_sens_curve_valid; beal_sens_curve_line; REAL_LE_DIV]);;

let BEAL_SENS_CURVE_VALID_LID_NONNEG = prove
 (`!(N:num) c r.
        beal_sens_curve_valid N c /\ &0 < r
        ==> &0 <= beal_sens_curve_lid N c r`,
  ASM_SMT_TAC[BEAL_SENS_CURVE_LE_LID; BEAL_SENS_CURVE_VALID_LINE_NONNEG]);;

let BEAL_SENS_CURVE_VALID_RADIAL_FULL = prove
 (`!(N:num) c.
        beal_sens_curve_valid N c
        ==> beal_prof_radial (&0) (beal_sens_curve_full c)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_sens_curve_full c =
    (\r. max (&0) (beal_sens_curve_h c - beal_sens_curve_q c / r))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; beal_sens_curve_full];
    ASM_SIMP_TAC[BEAL_PROF_RADIAL_HINGE; BEAL_SENS_CURVE_VALID_Q]]);;

let BEAL_SENS_CURVE_VALID_RADIAL_CAP = prove
 (`!(N:num) c.
        beal_sens_curve_valid N c
        ==> beal_prof_radial (&0) (beal_sens_curve_cap N c)`,
  ASM_SMT_TAC[BEAL_PROF_RADIAL_OF_LE; BEAL_SENS_CURVE_MEASURABLE_CAP;
    BEAL_SENS_CURVE_VALID_RADIAL_FULL; beal_sens_curve_cap;
    BEAL_SENS_CURVE_FULL_NONNEG; BEAL_SENS_CURVE_VALID_LID_NONNEG]);;

let BEAL_SENS_CURVE_VALID_RADIAL_RESID = prove
 (`!(N:num) c.
        beal_sens_curve_valid N c
        ==> beal_prof_radial (&0) (beal_sens_curve_resid N c)`,
  ASM_SMT_TAC[BEAL_PROF_RADIAL_OF_LE; BEAL_SENS_CURVE_MEASURABLE_RESID;
    BEAL_SENS_CURVE_RESID_NONNEG; BEAL_SENS_CURVE_VALID_RADIAL_FULL;
    BEAL_PROF_RADIAL_LE; BEAL_SENS_CURVE_VALID_RADIAL_CAP;
    beal_sens_curve_resid]);;

(* Listening to the full profile gives another hinge *)
let BEAL_SENS_CURVE_VALID_LISTEN_FULL = prove
 (`!(N:num) c r (j:num).
        beal_sens_curve_valid N c /\ &0 < r /\ j < N + 1
        ==> beal_sens_listen (beal_sens_curve_level c j)
                             (beal_sens_curve_slope c j)
                             (beal_sens_curve_full c) r =
            max (&0) (beal_sens_curve_h c - beal_sens_curve_level c j -
                      (beal_sens_curve_q c + beal_sens_curve_slope c j) / r)`,
  ASM_SMT_TAC[BEAL_SENS_CURVE_VALID_LINE_NONNEG; beal_sens_listen;
    beal_sens_curve_full; beal_sens_curve_line]);;

(* For every j *)
let BEAL_SENS_CURVE_VALID_RADIAL_PAY = prove
 (`!(N:num) c (j:num).
        beal_sens_curve_valid N c
        ==> beal_prof_radial (&0) (beal_sens_curve_pay N c j)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_PROF_RADIAL_OF_LE THEN
  EXISTS_TAC `beal_sens_curve_full c` THEN
  REWRITE_TAC[BEAL_SENS_CURVE_PAY_LE_FULL] THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[BEAL_SENS_CURVE_VALID_RADIAL_FULL]; ALL_TAC] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `beal_sens_curve_pay N c j =
      (\r. if beal_sens_curve_pivot N c r = j
           then beal_sens_curve_full c r else &0)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; beal_sens_curve_pay]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_MEASURABLE_ON_CASES THEN
    REWRITE_TAC[ETA_AX; BEAL_SENS_CURVE_MEASURABLE_PIVOT;
                BEAL_SENS_CURVE_MEASURABLE_FULL; REAL_MEASURABLE_ON_CONST];
    ASM_SMT_TAC[beal_sens_curve_pay; BEAL_SENS_CURVE_FULL_NONNEG]]);;

(* For every j *)
let BEAL_SENS_CURVE_VALID_RADIAL_COMP = prove
 (`!(N:num) c (j:num).
        beal_sens_curve_valid N c
        ==> beal_prof_radial (&0) (beal_sens_curve_comp N c j)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_PROF_RADIAL_OF_LE THEN
  EXISTS_TAC `beal_sens_curve_full c` THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[BEAL_SENS_CURVE_VALID_RADIAL_FULL]; ALL_TAC] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `beal_sens_curve_comp N c j =
      (\r. if beal_sens_curve_pivot N c r = j
           then &0 else beal_sens_curve_full c r)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; beal_sens_curve_comp]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_MEASURABLE_ON_CASES THEN
    REWRITE_TAC[ETA_AX; BEAL_SENS_CURVE_MEASURABLE_PIVOT;
                BEAL_SENS_CURVE_MEASURABLE_FULL; REAL_MEASURABLE_ON_CONST];
    ASM_SMT_TAC[beal_sens_curve_comp; BEAL_SENS_CURVE_FULL_NONNEG]]);;

(* The total savings when we withhold, for each noise, the part where that   *)
(* noise pays                                                                *)
let BEAL_SENS_CURVE_VALID_SUM_SAVINGS = prove
 (`!(N:num) c r.
        beal_sens_curve_valid N c /\ &0 < r
        ==> sum {j:num | j < N + 1}
              (\j. beal_sens_listen (beal_sens_curve_level c j)
                                    (beal_sens_curve_slope c j)
                                    (beal_sens_curve_full c) r -
                   beal_sens_listen (beal_sens_curve_level c j)
                                    (beal_sens_curve_slope c j)
                                    (beal_sens_curve_comp N c j) r) =
            beal_sens_curve_resid N c r`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `p = beal_sens_curve_pivot N c r` THEN
  SUBGOAL_THEN `p < N + 1` ASSUME_TAC THENL
   [ASM_MESON_TAC[BEAL_SENS_CURVE_PIVOT_LT]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `sum {j:num | j < N + 1}
        (\j. if j = p then beal_sens_curve_resid N c r else &0)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[SUM_EQ; beal_sens_listen; beal_sens_curve_comp;
     BEAL_SENS_CURVE_RESID_EQ; BEAL_SENS_CURVE_LID_EQ;
     BEAL_SENS_CURVE_VALID_LINE_NONNEG; beal_sens_curve_line];
    ASM_REWRITE_TAC[SUM_DELTA; IN_ELIM_THM]]);;

type_invention_error := false;;
