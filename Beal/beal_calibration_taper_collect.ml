(* ========================================================================= *)
(* Collecting upper bounds of readings: a finite family of readings, each    *)
(* bounded over a reading T by a constant, is jointly bounded over T by the  *)
(* sum of the constants; and the same with one request put last to claim a   *)
(* rebate.                                                                   *)
(*                                                                           *)
(*   BEAL_CAL_TAPER_COLLECT_P       the joint bound by the sum               *)
(*   BEAL_CAL_TAPER_COLLECT_CONST   the same with one constant for all       *)
(*   BEAL_CAL_TAPER_LAST_REBATE     with one request put last                *)
(*                                                                           *)
(* Encoding (the interface of the probe calculus:                            *)
(* Beal/beal_probe_calculus_definitions.ml and the reading laws).            *)
(* - L:beal_series with beal_pc_series L; A:I->beal_env with beal_pc_envs A; *)
(*   a reading is R:beal_probe with beal_pc_read L A R; the reading T is the *)
(*   variable tt. That R is bounded over tt by x is beal_pc_read_ub L A R tt *)
(*   x; the order of readings is beal_pc_read_le tt S; a constant c is the   *)
(*   asymptotic quantity \i. c.                                              *)
(* - The index type J of the family is a type variable; the family is taken  *)
(*   over a finite set s:J->bool and its supremum is beal_pc_read_fsup L A s *)
(*   R. All three theorems are stated for a finite set s                     *)
(*   (Beal/beal_calibration_taper_readings.ml and                            *)
(*   Beal/beal_calibration_taper_reserve.ml, which use them, sum over index  *)
(*   sets of codes and over {n | n < q}); the number of the readings is      *)
(*   CARD s; the index j of BEAL_CAL_TAPER_LAST_REBATE has j IN s.           *)
(* - Typing hypotheses: the series, the environments, the readings R j for   *)
(*   j IN s and tt; in BEAL_CAL_TAPER_LAST_REBATE the bound variable S of    *)
(*   the last hypothesis ranges over the readings.                           *)
(* Inputs: Beal/beal_probe_calculus_reading_laws.ml (the reading laws        *)
(* BEAL_PC_READ_UB_FINSET_SUP, _UB_MONO, _UB_SUP_LEFT, _UB_SUP_RIGHT,        *)
(* _UB_TRANS, BEAL_PC_READ_FSUP, _SUP, _FSUP_LE, _LE_FSUP, _FSUP_CLAUSES).   *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_probe_calculus_reading_laws.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let BEAL_CAL_TAPER_COLLECT_P = prove
 (`!(L:beal_series) A (s:J->bool) (R:J->beal_probe) tt (e:J->real).
        beal_pc_series L /\ beal_pc_envs A /\ FINITE s /\
        (!j. j IN s ==> beal_pc_read L A (R j)) /\ beal_pc_read L A tt /\
        (!j. j IN s ==> beal_pc_read_ub L A (R j) tt (\i. e j))
        ==> beal_pc_read_ub L A (beal_pc_read_fsup L A s R) tt
                                (\i. sum s e)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `A:I->beal_env`; `s:J->bool`; `R:J->beal_probe`;
    `(\j. tt):J->beal_probe`; `(\j i. e j):J->I->real`]
   BEAL_PC_READ_UB_FINSET_SUP) THEN
  ASM_SIMP_TAC[] THEN ASM_SMT_TAC[BEAL_PC_READ_UB_MONO; BEAL_PC_READ_LE_REFL;
    BEAL_PC_READ_FSUP; BEAL_PC_READ_FSUP_LE]);;

let BEAL_CAL_TAPER_COLLECT_CONST = prove
 (`!(L:beal_series) A (s:J->bool) (R:J->beal_probe) tt c.
        beal_pc_series L /\ beal_pc_envs A /\ FINITE s /\
        (!j. j IN s ==> beal_pc_read L A (R j)) /\ beal_pc_read L A tt /\
        (!j. j IN s ==> beal_pc_read_ub L A (R j) tt (\i. c))
        ==> beal_pc_read_ub L A (beal_pc_read_fsup L A s R) tt
                                (\i. &(CARD s) * c)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `A:I->beal_env`; `s:J->bool`; `R:J->beal_probe`;
    `tt:beal_probe`; `(\j. c):J->real`] BEAL_CAL_TAPER_COLLECT_P) THEN
  ASM_SIMP_TAC[SUM_CONST]);;

(* Buy all requests, putting one of them last to claim a rebate              *)
let BEAL_CAL_TAPER_LAST_REBATE = prove
 (`!(L:beal_series) A (s:J->bool) (R:J->beal_probe) tt (e:J->real) b j.
        beal_pc_series L /\ beal_pc_envs A /\ FINITE s /\ j IN s /\
        (!i. i IN s ==> beal_pc_read L A (R i)) /\ beal_pc_read L A tt /\
        (!i. i IN s ==> beal_pc_read_ub L A (R i) tt (\w. e i)) /\
        (!S. beal_pc_read L A S /\ beal_pc_read_le tt S /\
             (!i. i IN s /\ ~(i = j) ==> beal_pc_read_le (R i) S)
             ==> beal_pc_read_ub L A (R j) S (\w. e j - b))
        ==> beal_pc_read_ub L A (beal_pc_read_fsup L A s R) tt
                                (\w. sum s e - b)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `Q = beal_pc_read_fsup (L:beal_series) A (s DELETE (j:J)) R` THEN
  ABBREV_TAC `S = beal_pc_read_sup (tt:beal_probe) Q` THEN
  SUBGOAL_THEN
   `beal_pc_read_ub (L:beal_series) A S tt (\w. sum (s DELETE (j:J)) e)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_READ_UB_SUP_LEFT; BEAL_PC_READ_SUP_IDEM;
      BEAL_CAL_TAPER_COLLECT_P; FINITE_DELETE; BEAL_PC_READ_FSUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pc_read_ub (L:beal_series) A ((R:J->beal_probe) j) S (\w. e j - b)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SMT_TAC[BEAL_PC_READ_LE_SUP_LEFT; BEAL_PC_READ_LE_TRANS;
      BEAL_PC_READ_LE_SUP_RIGHT; BEAL_PC_READ_LE_FSUP; BEAL_PC_READ_SUP;
      BEAL_PC_READ_FSUP; FINITE_DELETE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pc_read_fsup (L:beal_series) A s (R:J->beal_probe) =
    beal_pc_read_sup (R j) Q`
  SUBST1_TAC THENL
   [EXPAND_TAC "Q" THEN
    REWRITE_TAC[GSYM(CONJUNCT2 BEAL_PC_READ_FSUP_CLAUSES)] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\w:I. sum s (e:J->real) - b) =
    (\w. (e j - b) + sum (s DELETE j) e)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[SUM_DELETE];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PC_READ_UB_TRANS THEN EXISTS_TAC `S:beal_probe` THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC BEAL_PC_READ_UB_MONO THEN
  MAP_EVERY EXISTS_TAC
   [`beal_pc_read_sup ((R:J->beal_probe) j) Q`;
    `beal_pc_read_sup (S:beal_probe) Q`] THEN
  ASM_SMT_TAC[BEAL_PC_READ_LE_REFL; BEAL_PC_READ_SUP;
    BEAL_PC_READ_UB_SUP_RIGHT; BEAL_PC_READ_SUP_LE;
    BEAL_PC_READ_LE_SUP_RIGHT; BEAL_PC_READ_FSUP; FINITE_DELETE]);;

type_invention_error := false;;
