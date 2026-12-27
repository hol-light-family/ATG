(* ========================================================================= *)
(* Prime rounding proof (RH_PRIMES_ROUND_STATEMENT, the proof of             *)
(* rh_primes_round_statement): apply finite sampling to the shifted          *)
(* logarithms of the primes in the window [X / b^2, X b^2]; the chosen       *)
(* lifts give the fundamental band L and its core, and the smoothed excess   *)
(* passes to the core band weights uniformly over the band H.                *)
(*                                                                           *)
(* Encoding:                                                                 *)
(*  - The primes in the window are the set of primes p with                  *)
(*    X / b^2 <= p <= X b^2 (RH_PRIMES_ROUND_PRIME_WINDOW gives finiteness   *)
(*    and the cardinality bound).                                            *)
(*  - The sum in rh_primes_smoothed is a finite sum; it is rewritten as a    *)
(*    sum over the window.                                                   *)
(*  - The threshold for b is that of RH_PRIMES_ROUND_EVENTUALLY_FITS         *)
(*    (RH/rh_primes_round_numerics.ml).                                      *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Library/floor.ml";;
needs "Library/prime.ml";;
needs "RH/rh_primes_round_statement.ml";;
needs "RH/rh_primes_round_band_lift.ml";;
needs "RH/rh_primes_round_numerics.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The prime window, log separation, support and weight bounds.              *)
(* ------------------------------------------------------------------------- *)

let RH_PRIMES_ROUND_PRIME_WINDOW = prove
 (`!b X. &0 < b /\ &0 < X
         ==> FINITE {p | prime p /\ X / b pow 2 <= &p /\ &p <= X * b pow 2} /\
             &(CARD {p | prime p /\ X / b pow 2 <= &p /\ &p <= X * b pow 2})
             <= X * b pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `X * b pow 2` FLOOR_POS) THEN ASM_SIMP_TAC[REAL_LE_MUL; REAL_LT_IMP_LE;
    REAL_POW_LE] THEN
  DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
  SUBGOAL_THEN
   `{p | prime p /\ X / b pow 2 <= &p /\ &p <= X * b pow 2} SUBSET 1..n`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_NUMSEG] THEN
    ASM_SMT_TAC[PRIME_GE_2; REAL_OF_NUM_LE; REAL_LE_FLOOR; INTEGER_CLOSED];
    ALL_TAC] THEN
  ASM_SMT_TAC[FINITE_SUBSET; FINITE_NUMSEG; CARD_SUBSET; CARD_NUMSEG_1;
    FLOOR]);;

let RH_PRIMES_ROUND_LOG_SEPARATION_LT = prove
 (`!U p q. 0 < q /\ q < p /\ &p <= U ==> &1 / U <= log(&p) - log(&q)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &q /\ &0 < &p /\ &q + &1 <= &p` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(SPEC `&q / &p - &1` LOG_LE_STRONG) THEN
  ASM_SIMP_TAC[REAL_ARITH `&1 + (x - &1) = x`; REAL_LT_DIV; LOG_DIV] THEN
  DISCH_TAC THEN
  TRANS_TAC REAL_LE_TRANS `&1 / &p` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LE_INV2];
    TRANS_TAC REAL_LE_TRANS `&1 - &q / &p` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    ASM_SIMP_TAC[REAL_FIELD `&0 < p ==> &1 - q / p = (p - q) / p`;
                 REAL_LE_DIV2_EQ] THEN
    ASM_REAL_ARITH_TAC]);;

let RH_PRIMES_ROUND_LOG_SEPARATION = prove
 (`!U p q. 0 < p /\ 0 < q /\ &p <= U /\ &q <= U /\ ~(p = q)
           ==> &1 / U <= abs(log(&p) - log(&q))`,
  ASM_SMT_TAC[RH_PRIMES_ROUND_LOG_SEPARATION_LT]);;

let RH_PRIMES_ROUND_SMOOTH_SUPPORT = prove
 (`!b X t v.
        &1 < b /\ &0 < X /\ abs t <= log b /\ &0 < v /\
        abs(log v - log X + t) <= log b / &2
        ==> X / b pow 2 <= v /\ v <= X * b pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONJ_TAC THEN MATCH_MP_TAC LOG_MONO_LE_REV THEN
  ASM_SMT_TAC[REAL_LT_DIV; REAL_LT_MUL; REAL_POW_LT; LOG_DIV; LOG_MUL; LOG_POW]);;

let RH_PRIMES_ROUND_WEIGHT_BOUND = prove
 (`!b X v.
        &0 < b /\ &0 < X /\ log(X * b pow 2) <= b /\
        X / b pow 2 <= v /\ v <= X * b pow 2
        ==> log v / v <= b pow 3 / X`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < X / b pow 2` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_DIV; REAL_POW_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < v` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `log v <= b` ASSUME_TAC THENL
   [ASM_SMT_TAC[LOG_MONO_LE];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `b / v` THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_DIV2_EQ]; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `b / (X / b pow 2)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[real_div; REAL_LE_LMUL; REAL_LE_INV2];
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN
    UNDISCH_TAC `&0 < b` THEN UNDISCH_TAC `&0 < X` THEN CONV_TAC REAL_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* Rounding at one scale.                                                    *)
(* ------------------------------------------------------------------------- *)

let RH_PRIMES_ROUND_ROUND_SCALE = prove
 (`!b m q N delta H d w.
        &1 < &q /\
        rh_primes_round_fits (log(&q)) (&b) (&m) (rh_primes_xval b m * &b pow 2)
                             (&b pow 3 / rh_primes_xval b m) (&N) delta /\
        rh_primes_band H /\
        rh_primes_band_carrier H SUBSET real_interval[&1 / &b,&b] /\
        (!p. prime p ==> &0 <= w p) /\ (!p. prime p ==> w p <= log(&p) / &p) /\
        rh_primes_smoothed b m q H d w
        ==> ?L core. rh_primes_band L /\ rh_primes_band core /\
                     rh_primes_regular_l b m q L core /\
                     rh_primes_band_excess b m q H core d w`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_primes_round_fits; rh_primes_smoothed] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &b` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < rh_primes_xval b m` ASSUME_TAC THENL
   [ASM_SIMP_TAC[rh_primes_xval; REAL_LT_MUL; REAL_POW_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < log(&q)` ASSUME_TAC THENL [ASM_SIMP_TAC[LOG_POS_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `0 < N` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM REAL_OF_NUM_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= &b pow 3 / rh_primes_xval b m` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  MP_TAC(SPECL [`&b`; `rh_primes_xval b m`] RH_PRIMES_ROUND_PRIME_WINDOW) THEN
  ABBREV_TAC
   `P = {p | prime p /\ rh_primes_xval b m / &b pow 2 <= &p /\
             &p <= rh_primes_xval b m * &b pow 2}` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!p. p IN P
        ==> prime p /\ 0 < p /\ &0 < &p /\
            rh_primes_xval b m / &b pow 2 <= &p /\
            &p <= rh_primes_xval b m * &b pow 2`
  ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN ASM_SMT_TAC[PRIME_GE_2];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p p'. p IN P /\ p' IN P /\ ~(p = p')
           ==> &1 / (rh_primes_xval b m * &b pow 2) <=
               abs((log(&p) - log(rh_primes_xval b m)) -
                   (log(&p') - log(rh_primes_xval b m)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_ARITH `(a - c) - (b - c) = a - b`] THEN
    MATCH_MP_TAC RH_PRIMES_ROUND_LOG_SEPARATION THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p p'. p IN P /\ p' IN P /\ ~(p = p')
           ==> &2 * (log(&q) / &N) <
               abs((log(&p) - log(rh_primes_xval b m)) -
                   (log(&p') - log(rh_primes_xval b m))) /\
               &6 * delta <
               abs((log(&p) - log(rh_primes_xval b m)) -
                   (log(&p') - log(rh_primes_xval b m)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN (P:num->bool)
        ==> &0 <= (w:num->real) p /\ w p <= &b pow 3 / rh_primes_xval b m`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_PRIMES_ROUND_WEIGHT_BOUND]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(&N * (&(CARD(P:num->bool)) * &(CARD P))) * (&18 * delta) <=
    (log(&q) / &N / &2) / &N`
  ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `(&N * ((rh_primes_xval b m * &b pow 2) * (rh_primes_xval b
      m * &b pow 2))) * (&18 * delta)` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[REAL_LE_LMUL; REAL_LE_MUL2];
      ONCE_REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`log(&q)`; `N:num`; `P:num->bool`;
                 `\p. log(&p) - log(rh_primes_xval b m)`; `delta:real`]
    RH_PRIMES_ROUND_EXISTS_DISPERSING_MESH) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `dd:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`log(&q)`; `N:num`; `dd:real`; `P:num->bool`;
                 `\p. log(&p) - log(rh_primes_xval b m)`; `w:num->real`;
                 `W:real->real`; `log(&b)`; `delta:real`;
                 `&b pow 3 / rh_primes_xval b m`; `&m`; `&b / &m / &2`]
    RH_PRIMES_ROUND_MESH_SAMPLE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num->real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`b:num`; `m:num`; `q:num`; `N:num`; `dd:real`; `a:num->real`;
                `delta:real`] RH_PRIMES_ROUND_MESH_REALIZE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[REAL_OF_NUM_POW]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `L:real#real->bool`
   (X_CHOOSE_THEN `core:real#real->bool` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`L:real#real->bool`; `core:real#real->bool`] THEN
  ASM_REWRITE_TAC[rh_primes_band_excess] THEN
  X_GEN_TAC `s:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < s` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RH_PRIMES_BAND_POS_OF_MEM]; ALL_TAC] THEN
  SUBGOAL_THEN `abs(log s) <= log(&b)` ASSUME_TAC THENL
   [SUBGOAL_THEN `&1 / &b <= s /\ s <= &b` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[IN_REAL_INTERVAL]; ALL_TAC] THEN
    SUBGOAL_THEN `log(&1 / &b) <= log s /\ log s <= log(&b)` MP_TAC THENL
     [ASM_SIMP_TAC[LOG_MONO_LE; REAL_LT_DIV; REAL_LT_01];
      ASM_SIMP_TAC[LOG_DIV; REAL_LT_01; LOG_1] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sum {p | prime p /\
             abs(log(&p) - log(rh_primes_xval b m) + log s) <= log(&b) / &2}
        (\p. w p * W(log(&p) - log(rh_primes_xval b m) + log s)) =
    sum P (\p. w p * (if abs(log(&p) - log(rh_primes_xval b m) + log s) <=
                         log(&b) / &2
                      then W(log(&p) - log(rh_primes_xval b m) + log s)
                      else &0))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `{p | prime p /\
           abs(log(&p) - log(rh_primes_xval b m) + log s) <= log(&b) / &2} =
      {p | p IN P /\
           abs(log(&p) - log(rh_primes_xval b m) + log s) <= log(&b) / &2}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `p:num` THEN
      EQ_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
      EXPAND_TAC "P" THEN ASM_SMT_TAC[RH_PRIMES_ROUND_SMOOTH_SUPPORT; PRIME_GE_2];
      REWRITE_TAC[SUM_RESTRICT_SET] THEN ASM_SMT_TAC[SUM_EQ]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&2 * log(&b) / log(&q) * (&b pow 3 / rh_primes_xval b m) +
    &(CARD(P:num->bool)) * ((&b pow 3 / rh_primes_xval b m) * (&2 * (log(&q) / &N)))
    <= &b / &m / &2`
  ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `&2 * log(&b) / log(&q) * (&b pow 3 / rh_primes_xval b m) +
      (rh_primes_xval b m * &b pow 2) * ((&b pow 3 / rh_primes_xval b m) * (&2 *
      (log(&q) / &N)))` THEN
    ASM_SMT_TAC[REAL_LE_LADD; REAL_LE_RMUL; REAL_LE_MUL];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `log s` o
    check (fun th -> is_forall(concl th) &&
                     can (find_term ((=) `abs`)) (concl th) &&
                     can (find_term ((=) `CARD:(num->bool)->num`)) (concl th))) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`P:num->bool`; `w:num->real`; `s:real`;
                                `rh_primes_xval b m`]) THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Uniform prime rounding.                                                   *)
(* ------------------------------------------------------------------------- *)

let RH_PRIMES_ROUND_STATEMENT = prove
 (`rh_primes_round_statement`,
  REWRITE_TAC[rh_primes_round_statement] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`log(&q)`; `J:num`] RH_PRIMES_ROUND_EVENTUALLY_FITS) THEN
  ASM_SIMP_TAC[LOG_POS_LT; REAL_OF_NUM_LT] THEN
  DISCH_THEN(X_CHOOSE_TAC `b0:num`) THEN EXISTS_TAC `b0:num` THEN
  ASM_SMT_TAC[RH_PRIMES_ROUND_ROUND_SCALE]);;
