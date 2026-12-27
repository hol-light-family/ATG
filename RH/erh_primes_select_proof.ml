(* ========================================================================= *)
(* Weighted excess via a dominant pole (ERH_PRIMES_SELECTS; the general      *)
(* version of RH/rh_primes_select_proof.ml): the family version of the       *)
(* dominance lemma (RH/erh_primes_select_dominance.ml), applied to the       *)
(* coefficients r g z A z of the finite Gaussian explicit formula, with the  *)
(* exponents tailored to the integer scales X = m^2 b^100, m = b^J           *)
(* (delta J = 50 / (2 J + 100)), and the good windows packed into a regular  *)
(* band of dilations.                                                        *)
(*                                                                           *)
(* The K-independent part is taken from RH/rh_primes_select_proof.ml:        *)
(* rh_primes_selection_delta, RH_PRIMES_SELECTION_DELTA_POS,                 *)
(* RH_PRIMES_SELECTION_DELTA_SMALL, RH_PRIMES_SELECTION_ERROR_MARGIN,        *)
(* RH_PRIMES_SELECTION_SCALE_LOGS and RH_PRIMES_SELECTION_PACK.              *)
(*                                                                           *)
(* Encoding:                                                                 *)
(*  - ERH_PRIMES_SELECTS states the predicate erh_primes_selects G for       *)
(*    every carrier set G:A->bool and every type A (see                      *)
(*    RH/erh_primes_select_statement.ml).                                    *)
(*  - Limits enter as explicit thresholds (RH_PRIMES_SELECTION_DELTA_SMALL   *)
(*    and the choice of b0 in ERH_PRIMES_SELECTS), as in                     *)
(*    RH/rh_primes_select_proof.ml.                                          *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/erh_primes_select_statement.ml";;
needs "RH/erh_primes_select_dominance.ml";;
needs "RH/rh_primes_select_proof.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Weighted excess by selection of the dominant pole contribution.           *)
(* ------------------------------------------------------------------------- *)

let ERH_PRIMES_SELECTS = prove
 (`!G:A->bool. erh_primes_selects G`,
  REWRITE_TAC[erh_primes_selects] THEN X_GEN_TAC `G:A->bool` THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `g0:A` (X_CHOOSE_THEN `rho:complex`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPEC `&1 / &1000` RH_PRIMES_SELECTION_DELTA_SMALL) THEN
  ANTS_TAC THENL [REAL_ARITH_TAC; DISCH_THEN(X_CHOOSE_TAC `J1:num`)] THEN
  MP_TAC(SPEC `(Re rho - &1 / &2) / &10` RH_PRIMES_SELECTION_DELTA_SMALL) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN(X_CHOOSE_TAC `J2:num`)] THEN
  EXISTS_TAC `MAX 1 (MAX J1 J2)` THEN X_GEN_TAC `J:num` THEN
  REWRITE_TAC[ARITH_RULE `MAX a (MAX b c) <= x <=> a <= x /\ b <= x /\ c <= x`] THEN
  STRIP_TAC THEN X_GEN_TAC `q:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `&0 < rh_primes_selection_delta J /\ rh_primes_selection_delta J < &1 / &1000 /\
    &1 / &2 + &10 * rh_primes_selection_delta J < Re rho`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_PRIMES_SELECTION_DELTA_POS];
    ALL_TAC] THEN
  ABBREV_TAC `delta = rh_primes_selection_delta J` THEN
  FIRST_ASSUM(MP_TAC o SPEC `delta:real` o
    GEN_REWRITE_RULE I [erh_primes_gaussian_explicit]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `rho:complex`) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [EXISTS_TAC `g0:A` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:real`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "c0"))) THEN
  ABBREV_TAC `B = --(&1) / &2 + &6 * delta` THEN
  SUBGOAL_THEN `&0 < Re rho - &1 - B` ASSUME_TAC THENL
   [EXPAND_TAC "B" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &1 + Im rho pow 2` ASSUME_TAC THENL
   [MP_TAC(SPEC `Im rho` REAL_LE_POW_2) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `?c. &0 < c /\ c < c0 /\ c * (&1 + Im rho pow 2) < Re rho - &1 - B`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < (Re rho - &1 - B) / (&1 + Im rho pow 2)` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `min c0 ((Re rho - &1 - B) / (&1 + Im rho pow 2)) / &2` THEN
    REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    TRANS_TAC REAL_LET_TRANS `((Re rho - &1 - B) / (&1 + Im rho pow 2)) / &2 * (&1 + Im
      rho pow 2)` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[REAL_LE_RMUL];
      ASM_SIMP_TAC[REAL_FIELD `&0 < y ==> (x / y) / &2 * y = x / &2`] THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `B < rh_primes_selection_score c rho (&0)` ASSUME_TAC THENL
   [REWRITE_TAC[rh_primes_selection_score; REAL_SUB_RZERO; REAL_MUL_RID] THEN
    MP_TAC(SPECL [`c:real`; `(Re rho - &1) pow 2`] REAL_LE_MUL) THEN
    ASM_SMT_TAC[REAL_LE_POW_2];
    ALL_TAC] THEN
  REMOVE_THEN "c0" (MP_TAC o SPEC `c:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `S:complex->bool` MP_TAC) THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(MP_TAC o SPEC `log(&q)`) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC LOG_POS_LT THEN REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC;
    DISCH_THEN(X_CHOOSE_THEN `A:complex->complex` MP_TAC)] THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `T0:real` (LABEL_TAC "W")) THEN
  MP_TAC(ISPECL [`c:real`; `B:real`; `delta / &50`; `S:complex->bool`;
                 `rho:complex`; `G:A->bool`;
                 `\g z. (r:A->complex->complex) g z * A z`]
    ERH_PRIMES_SELECTION_DOMINANT_WINDOWS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_ENTIRE; DE_MORGAN_THM] THEN REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      ASM_SMT_TAC[];
      ASM_SMT_TAC[CNJ_MUL];
      X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[VSUM_COMPLEX_RMUL] THEN
      SUBGOAL_THEN `vsum G (\g. (r:A->complex->complex) g z) = Cx(&0)`
        (fun th -> REWRITE_TAC[th; COMPLEX_MUL_LZERO]) THEN
      SUBGOAL_THEN `z = Cx(Re z)` SUBST1_TAC THENL
       [ASM_REWRITE_TAC[COMPLEX_EQ; RE_CX; IM_CX]; ALL_TAC] THEN
      ASM_SMT_TAC[]];
    REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:A` (X_CHOOSE_THEN `lo:real`
      (X_CHOOSE_THEN `hi:real`
      (X_CHOOSE_THEN `L:real` (X_CHOOSE_THEN `l:real` MP_TAC))))) THEN
    REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    DISCH_THEN(X_CHOOSE_THEN `T0':real` ASSUME_TAC)] THEN
  MP_TAC(SPEC_ALL RH_PRIMES_SELECTION_PACK) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:real`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pack"))) THEN
  MAP_EVERY EXISTS_TAC [`g:A`; `k:real`] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `exp(max (&1) (max (&1 / k) (max T0 T0')))` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN EXISTS_TAC `MAX 4 N` THEN
  X_GEN_TAC `b:num` THEN REWRITE_TAC[ARITH_RULE `MAX a c <= x <=> a <= x /\ c <= x`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &b /\ &4 <= &b` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT; REAL_OF_NUM_LE] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `max (&1) (max (&1 / k) (max T0 T0')) <= log(&b)` ASSUME_TAC THENL
   [ASM_SMT_TAC[LOG_EXP; LOG_MONO_LE_IMP; REAL_EXP_POS_LT];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL RH_PRIMES_SELECTION_SCALE_LOGS) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ASM_REWRITE_TAC[]] THEN STRIP_TAC THEN
  SUBGOAL_THEN `log(&(b EXP J)) = &J * log(&b)` ASSUME_TAC THENL
   [SIMP_TAC[GSYM REAL_OF_NUM_POW; LOG_POW; ASSUME `&0 < &b`]; ALL_TAC] THEN
  SUBGOAL_THEN `log(&b) <= log(&(b EXP J))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN
    MP_TAC(SPECL [`&J - &1`; `log(&b)`] REAL_LE_MUL) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `hi * log(rh_primes_xval b (b EXP J)) <= log(&b)` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `delta / &50 * log(rh_primes_xval b (b EXP J))` THEN
    ASM_SMT_TAC[REAL_LE_RMUL];
    ALL_TAC] THEN
  REMOVE_THEN "pack" (MP_TAC o SPECL
   [`b:num`; `b EXP J`; `log(rh_primes_xval b (b EXP J))`;
    `\u. exp(B * log(rh_primes_xval b (b EXP J))) <=
         sum S (\z. Re(((r:A->complex->complex) g z * A z) *
                    cexp(rh_primes_selection_phase c
                           (log(rh_primes_xval b (b EXP J))) u z)))`]) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `H:real#real->bool` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "car"))))] THEN
  EXISTS_TAC `H:real#real->bool` THEN ASM_REWRITE_TAC[rh_primes_smoothed] THEN
  REMOVE_THEN "W" (MP_TAC o SPEC `log(rh_primes_xval b (b EXP J))`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `W:real->real` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "W"))))) THEN
  EXISTS_TAC `W:real->real` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `s:real` THEN DISCH_TAC THEN
  REMOVE_THEN "car" (MP_TAC o SPEC `s:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "P"))) THEN
  REMOVE_THEN "W" (MP_TAC o SPECL [`g:A`; `log s`; `log(&b) / &2`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[RE_DIV_CX; RE_CX; REAL_FIELD `x * &1 / y = x / y`] THEN
  MP_TAC(SPECL [`&b:real`; `&(b EXP J):real`; `log(rh_primes_xval b (b EXP J))`;
                `delta:real`] RH_PRIMES_SELECTION_ERROR_MARGIN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LT; EXP_LT_0] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "P" MP_TAC THEN
  EXPAND_TAC "B" THEN
  REWRITE_TAC[rh_primes_selection_phase; GSYM COMPLEX_MUL_ASSOC] THEN
  REAL_ARITH_TAC);;
