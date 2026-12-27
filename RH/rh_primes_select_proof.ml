(* ========================================================================= *)
(* Weighted excess via a dominant pole (RH_PRIMES_SELECTS), the case         *)
(* K = Q: the dominance lemma (RH/rh_primes_select_dominance.ml) applied     *)
(* to the finite Gaussian explicit formula, with the exponents tailored to   *)
(* the integer scales X = m^2 b^100, m = b^J (delta J = 50 / (2 J + 100)),   *)
(* and the good windows packed into a regular band of dilations.             *)
(*                                                                           *)
(* Encoding:                                                                 *)
(*  - K = Q (single weight, d = 1), see RH/rh_primes_select_statement.ml.    *)
(*  - Limits enter as explicit thresholds (RH_PRIMES_SELECTION_DELTA_SMALL   *)
(*    and the choice of b0 in RH_PRIMES_SELECTS).                            *)
(*  - In the proof of RH_PRIMES_SELECTION_PACK the band H is the image of    *)
(*    {i | i < n} under i |-> (exp(x i), exp(x i + l)).                      *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_primes_select_statement.ml";;
needs "RH/rh_primes_select_dominance.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The exponents: delta J = 50 / (2 J + 100), the error margin and the       *)
(* logarithms of the scales.                                                 *)
(* ------------------------------------------------------------------------- *)

let rh_primes_selection_delta = new_definition
 `rh_primes_selection_delta (J:num) = &50 / (&2 * &J + &100)`;;

let RH_PRIMES_SELECTION_DELTA_POS = prove
 (`!J. &0 < rh_primes_selection_delta J`,
  ASM_SMT_TAC[rh_primes_selection_delta; REAL_LT_DIV]);;

let RH_PRIMES_SELECTION_DELTA_SMALL = prove
 (`!e. &0 < e ==> ?J0. !J. J0 <= J ==> rh_primes_selection_delta J < e`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `&25 / e` REAL_ARCH_SIMPLE) THEN
  ASM_SMT_TAC[rh_primes_selection_delta; REAL_LT_LDIV_EQ]);;

let RH_PRIMES_SELECTION_ERROR_MARGIN = prove
 (`!b m tt delta.
        &4 <= b /\ &0 < m /\ delta * tt = &50 * log b /\
        log m = (&1 / &2 - delta) * tt
        ==> &2 * (b / m) + exp((--(&1) / &2 + &5 * delta) * tt) <=
            exp((--(&1) / &2 + &6 * delta) * tt)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(--(&1) / &2 + &6 * delta) * tt =
                delta * tt + (--(&1) / &2 + &5 * delta) * tt`
  SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_EXP_ADD] THEN
  MP_TAC(SPECL [`&4`; `exp(delta * tt)`; `exp((--(&1) / &2 + &5 * delta) * tt)`]
    REAL_LE_RMUL) THEN
  ASM_SMT_TAC[REAL_EXP_POS_LE; REAL_LE_TRANS; EXP_LOG; REAL_EXP_MONO_LE; LOG_POS_LT;
    REAL_EXP_SUB]);;

let RH_PRIMES_SELECTION_SCALE_LOGS = prove
 (`!J b. 1 <= b
         ==> rh_primes_selection_delta J *
             log(rh_primes_xval b (b EXP J)) = &50 * log(&b) /\
             log(&(b EXP J)) =
             (&1 / &2 - rh_primes_selection_delta J) *
             log(rh_primes_xval b (b EXP J))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `log(rh_primes_xval b (b EXP J)) = (&2 * &J + &100) * log(&b)`
  SUBST1_TAC THENL
   [REWRITE_TAC[rh_primes_xval; GSYM REAL_OF_NUM_POW] THEN
    ASM_SMT_TAC[LOG_MUL; LOG_POW; REAL_POW_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &b` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM REAL_OF_NUM_POW; LOG_POW; rh_primes_selection_delta] THEN
  SUBGOAL_THEN `&0 < &2 * &J + &100` MP_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_MUL; REAL_OF_NUM_ADD; REAL_OF_NUM_LT] THEN ARITH_TAC;
    CONV_TAC REAL_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* Filling a dilation band with windows from consecutive blocks.             *)
(* ------------------------------------------------------------------------- *)

let RH_PRIMES_SELECTION_PACK = prove
 (`!lo hi L l.
        &0 < lo /\ lo < hi /\ &0 < L /\ &0 < l
        ==> ?c. &0 < c /\
                !b m tt P.
                   1 <= b /\ &1 / c <= log(&m) /\ log(&m) <= tt /\
                   hi * tt <= log(&b) /\
                   (!t. lo * tt <= t /\ t + L <= hi * tt
                        ==> ?x. t <= x /\ x + l <= t + L /\
                                !u. x <= u /\ u <= x + l ==> P u)
                   ==> ?H. rh_primes_band H /\ rh_primes_regular_h b m c H /\
                           !s. s IN rh_primes_band_carrier H
                               ==> &0 <= log s /\ log s <= log(&b) /\ P(log s)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?c. &0 < c /\ c <= &1 / &2 /\ c <= l /\ &2 * c * L <= hi - lo`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `min (&1 / &2) (min l ((hi - lo) / (&2 * L)))` THEN
    REWRITE_TAC[REAL_LT_MIN; REAL_MIN_LE] THEN REPEAT CONJ_TAC THENL
     [REAL_ARITH_TAC; ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
      REAL_ARITH_TAC; REAL_ARITH_TAC;
      TRANS_TAC REAL_LE_TRANS `&2 * (hi - lo) / (&2 * L) * L` THEN CONJ_TAC THENL
       [ASM_SMT_TAC[REAL_LE_RMUL];
        MATCH_MP_TAC REAL_EQ_IMP_LE THEN UNDISCH_TAC `&0 < L` THEN
        CONV_TAC REAL_FIELD]];
    ALL_TAC] THEN
  EXISTS_TAC `c:real` THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= c * log(&m)` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_LDIV_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < log(&m) /\ &0 < tt` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_DIV]; ALL_TAC] THEN
  MP_TAC(SPEC `c * log(&m)` FLOOR_POS) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN(X_CHOOSE_TAC `n0:num`)] THEN
  ABBREV_TAC `n = n0 + 1` THEN
  SUBGOAL_THEN `c * log(&m) <= &n /\ &n <= &2 * c * log(&m)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FLOOR]; ALL_TAC] THEN
  SUBGOAL_THEN `&n * L <= (hi - lo) * tt` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `(&2 * c * log(&m)) * L` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `(hi - lo) * log(&m)` THEN
    CONJ_TAC THENL
     [MP_TAC(SPECL [`&2 * c * L`; `hi - lo`; `log(&m)`] REAL_LE_RMUL) THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < n ==> ?x. lo * tt + &i * L <= x /\ x + l <= (lo * tt + &i * L) + L /\
                      !u. x <= u /\ u <= x + l ==> P u`
  MP_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[REAL_LE_MUL];
      SUBGOAL_THEN `&i + &1 <= &n` ASSUME_TAC THENL
       [REWRITE_TAC[REAL_OF_NUM_ADD; REAL_OF_NUM_LE] THEN ASM_ARITH_TAC;
        ALL_TAC] THEN
      MP_TAC(SPECL [`&i + &1`; `&n:real`; `L:real`] REAL_LE_RMUL) THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:num->real` (LABEL_TAC "x")) THEN
  SUBGOAL_THEN `!i j. i < j /\ j < (n:num) ==> (x:num->real) i + l <= x j`
  (LABEL_TAC "sep") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "x" (MP_TAC o SPEC `i:num`) THEN
    USE_THEN "x" (MP_TAC o SPEC `j:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
    SUBGOAL_THEN `&i + &1 <= &j` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_ADD; REAL_OF_NUM_LE] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPECL [`&i + &1`; `&j:real`; `L:real`] REAL_LE_RMUL) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `IMAGE (\i. (exp((x:num->real) i),exp(x i + l))) {i:num | i < n}` THEN
  SUBGOAL_THEN
   `!s. s IN rh_primes_band_carrier (IMAGE (\i. (exp((x:num->real) i),exp(x i + l))) {i:num | i < n})
        <=> ?i:num. i < n /\ x i <= log s /\ log s <= x i + l /\ &0 < s`
  (LABEL_TAC "car") THENL
   [GEN_TAC THEN REWRITE_TAC[rh_primes_band_carrier; IN_ELIM_THM; EXISTS_IN_IMAGE] THEN
    ASM_SMT_TAC[REAL_EXP_POS_LT; EXP_LOG; REAL_EXP_MONO_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s IN rh_primes_band_carrier (IMAGE (\i. (exp((x:num->real) i),exp(x i + l))) {i:num | i < n})
        ==> &0 <= log s /\ log s <= log(&b) /\ P(log s)`
  (LABEL_TAC "inP") THENL
   [GEN_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    USE_THEN "x" (MP_TAC o SPEC `i:num`) THEN
    MP_TAC(SPECL [`&i + &1`; `&n:real`; `L:real`] REAL_LE_RMUL) THEN
    ASM_SMT_TAC[REAL_LE_MUL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [SIMP_TAC[rh_primes_band; FINITE_IMAGE; FINITE_NUMSEG_LT; FORALL_IN_IMAGE; IN_ELIM_THM;
      REAL_EXP_POS_LT; REAL_EXP_MONO_LT; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    ASM_SMT_TAC[REAL_EXP_MONO_LE];
    ALL_TAC] THEN
  REWRITE_TAC[rh_primes_regular_h; rh_primes_band_card] THEN
  SUBGOAL_THEN
   `CARD (IMAGE (\i. (exp((x:num->real) i),exp(x i + l))) {i:num | i < n}) = n`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC RAND_CONV [GSYM CARD_NUMSEG_LT] THEN
    MATCH_MP_TAC CARD_IMAGE_INJ THEN REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN
    REWRITE_TAC[PAIR_EQ; REAL_EXP_INJ] THEN STRIP_TAC THEN
    MATCH_MP_TAC(ARITH_RULE `~(i < j) /\ ~(j < i) ==> i = (j:num)`) THEN
    CONJ_TAC THEN DISCH_TAC THENL
     [REMOVE_THEN "sep" (MP_TAC o SPECL [`i:num`; `j:num`]);
      REMOVE_THEN "sep" (MP_TAC o SPECL [`j:num`; `i:num`])] THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; IN_REAL_INTERVAL] THEN X_GEN_TAC `s:real` THEN
    DISCH_TAC THEN
    REMOVE_THEN "inP" (MP_TAC o SPEC `s:real`) THEN
    REMOVE_THEN "car" (MP_TAC o SPEC `s:real`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `&1 <= s /\ s <= &b` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[REAL_EXP_0; EXP_LOG; REAL_EXP_MONO_LE]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN TRANS_TAC REAL_LE_TRANS `&1` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&1 <= &b` MP_TAC THENL
     [ASM_REWRITE_TAC[REAL_OF_NUM_LE]; ALL_TAC] THEN
    SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&1 <= x ==> &0 < x`] THEN REAL_ARITH_TAC;
    ASM_SMT_TAC[REAL_LE_TRANS; REAL_MUL_ASSOC; REAL_LE_RMUL; REAL_LE_RDIV_EQ];
    REWRITE_TAC[FORALL_IN_IMAGE; IN_ELIM_THM; LOG_EXP] THEN
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Weighted excess by selection of the dominant pole.                        *)
(* ------------------------------------------------------------------------- *)

let RH_PRIMES_SELECTS = prove
 (`rh_primes_selects`,
  REWRITE_TAC[rh_primes_selects] THEN
  REPEAT GEN_TAC THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `rho:complex` STRIP_ASSUME_TAC) THEN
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
   [ASM_SMT_TAC[RH_PRIMES_SELECTION_DELTA_POS]; ALL_TAC] THEN
  ABBREV_TAC `delta = rh_primes_selection_delta J` THEN
  FIRST_ASSUM(MP_TAC o SPEC `delta:real` o GEN_REWRITE_RULE I [rh_primes_gaussian_explicit]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `rho:complex`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "c0"))) THEN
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
    TRANS_TAC REAL_LET_TRANS `((Re rho - &1 - B) / (&1 + Im rho pow 2)) / &2 * (&1 + Im rho pow 2)`
      THEN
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
  REMOVE_THEN "c0" (MP_TAC o SPEC `c:real`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `S:complex->bool` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `log(&q)` o check (fun th ->
    can (find_term ((=) `cexp`)) (concl th) && is_forall (concl th))) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC LOG_POS_LT THEN REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC;
    DISCH_THEN(X_CHOOSE_THEN `A:complex->complex` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`c:real`; `B:real`; `delta / &50`; `S:complex->bool`;
                 `rho:complex`; `\z. (r:complex->complex) z * A z`]
    RH_PRIMES_SELECTION_DOMINANT_WINDOWS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_ENTIRE] THEN REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      ASM_SIMP_TAC[];
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN ASM_SIMP_TAC[CNJ_MUL];
      X_GEN_TAC `z:complex` THEN REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(r:complex->complex) z = Cx(&0)`
        (fun th -> ASM_SMT_TAC[th]) THEN
      SUBGOAL_THEN `z = Cx(Re z)` SUBST1_TAC THENL
       [ASM_REWRITE_TAC[COMPLEX_EQ; RE_CX; IM_CX]; ALL_TAC] THEN
      ASM_SIMP_TAC[]];
    REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `lo:real` (X_CHOOSE_THEN `hi:real`
      (X_CHOOSE_THEN `L:real` (X_CHOOSE_THEN `l:real` STRIP_ASSUME_TAC))))] THEN
  MP_TAC(SPEC_ALL RH_PRIMES_SELECTION_PACK) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pack"))) THEN
  EXISTS_TAC `k:real` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `exp(max (&1) (max (&1 / k) (max T0 T0')))` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN EXISTS_TAC `MAX 4 N` THEN
  X_GEN_TAC `b:num` THEN REWRITE_TAC[ARITH_RULE `MAX a c <= x <=> a <= x /\ c <= x`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &b /\ &4 <= &b` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT; REAL_OF_NUM_LE] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `max (&1) (max (&1 / k) (max T0 T0')) <= log(&b)` ASSUME_TAC THENL
   [ASM_SMT_TAC[LOG_EXP; LOG_MONO_LE_IMP; REAL_EXP_POS_LT]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL RH_PRIMES_SELECTION_SCALE_LOGS) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ASM_REWRITE_TAC[]] THEN STRIP_TAC THEN
  SUBGOAL_THEN `log(&b) <= log(&(b EXP J))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN
    MP_TAC(SPECL [`&J - &1`; `log(&b)`] REAL_LE_MUL) THEN
    ASM_SMT_TAC[REAL_OF_NUM_POW; LOG_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `hi * log(rh_primes_xval b (b EXP J)) <= log(&b)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `delta / &50 * log(rh_primes_xval b (b EXP J))` THEN ASM_SMT_TAC[REAL_LE_RMUL];
    ALL_TAC] THEN
  REMOVE_THEN "pack" (MP_TAC o SPECL
   [`b:num`; `b EXP J`; `log(rh_primes_xval b (b EXP J))`;
    `\u. exp(B * log(rh_primes_xval b (b EXP J))) <=
         sum S (\z. Re(((r:complex->complex) z * A z) *
                    cexp(rh_primes_selection_phase c
                           (log(rh_primes_xval b (b EXP J))) u z)))`]) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `H:real#real->bool` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "car"))))] THEN
  EXISTS_TAC `H:real#real->bool` THEN ASM_REWRITE_TAC[rh_primes_smoothed] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `log(rh_primes_xval b (b EXP J))` o
    check (let tm = `T0:real` in fun th -> can (find_term ((=) tm)) (concl th) &&
                     is_forall (concl th))) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `W:real->real` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "W"))))) THEN
  EXISTS_TAC `W:real->real` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `s:real` THEN DISCH_TAC THEN
  REMOVE_THEN "car" (MP_TAC o SPEC `s:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "P"))) THEN
  REMOVE_THEN "W" (MP_TAC o SPECL [`log s`; `log(&b) / &2`]) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[RE_CX; REAL_MUL_RID; REAL_DIV_1] THEN
  MP_TAC(SPECL [`&b:real`; `&(b EXP J):real`; `log(rh_primes_xval b (b EXP J))`;
                `delta:real`] RH_PRIMES_SELECTION_ERROR_MARGIN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LT; EXP_LT_0] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "P" MP_TAC THEN
  EXPAND_TAC "B" THEN
  REWRITE_TAC[rh_primes_selection_phase; GSYM COMPLEX_MUL_ASSOC] THEN
  REAL_ARITH_TAC);;
