(* ========================================================================= *)
(* Funding the path. At each scale X, with initial and final scales L and    *)
(* Y, the interpolation parameter is                                         *)
(*   sigma = exp(-X/(16 s)) + exp(-L/(16 s)) sqrt(X/Y),                      *)
(* and with overhead s L = exp(L/(128 s)) the step budgets                   *)
(*   h = overhead^2 (Y / strip s L) sqrt(X/Y),  l = overhead^2 sigma         *)
(* sum to at most Y exp L and exp(-L/(64 s)) respectively (the strip errors  *)
(* decay geometrically and the square roots telescope).                      *)
(*                                                                           *)
(* Encoding: as in ABC/abc_transport_expansion_schedule.ml. The main         *)
(* theorems are ABC_TRANSPORT_EXPANSION_LEVEL_SUCC,                          *)
(* ABC_TRANSPORT_EXPANSION_SCHEDULED_WITH_LOWER_BOUND and                    *)
(* ABC_TRANSPORT_EXPANSION_SCHEDULED. The lemmas                             *)
(* ABC_TRANSPORT_EXPANSION_LARGE_... (overhead bounds,                       *)
(* ABC_TRANSPORT_EXPANSION_LARGE_SIGMA_SMALL, _OFFSETS, _LEAKAGE,            *)
(* _CHARGE_LE, _FUNDED, the sums over the grid) are internal; they all       *)
(* have the hypotheses &10 pow 6 <= s /\ s <= R /\ R pow 8 <= L.             *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_transport_expansion_schedule.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let ABC_TRANSPORT_EXPANSION_LEVEL_SUCC = prove
 (`!s L i.
        abc_transport_expansion_level s L (i + 1) =
        (&1 + &1 / (&8 * s)) * abc_transport_expansion_level s L i`,
  REWRITE_TAC[abc_transport_expansion_level; GSYM ADD1; real_pow] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The budgets exist, with explicit thresholds.                              *)
(* ------------------------------------------------------------------------- *)

let ABC_TRANSPORT_EXPANSION_LARGE_BASICS = prove
 (`!s R L. &10 pow 6 <= s /\ s <= R /\ R pow 8 <= L
           ==> &1 <= s /\ &0 < s /\ &1 <= R /\ &0 < R /\ &2 <= L /\ &0 < L /\
               &128000 <= R pow 3`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&1000000 <= R` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `R <= R pow 8 /\ &1000000 <= R pow 3` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_POW_1] THEN
      MATCH_MP_TAC REAL_POW_MONO THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ARITH_TAC];
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `R pow 1` THEN
      CONJ_TAC THENL [ASM_REWRITE_TAC[REAL_POW_1];
                      MATCH_MP_TAC REAL_POW_MONO THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ARITH_TAC]]];
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let ABC_TRANSPORT_EXPANSION_LARGE_LOG_OVERHEAD = prove
 (`!s R L. &10 pow 6 <= s /\ s <= R /\ R pow 8 <= L
           ==> &1000 * R pow 4 <= L / (&128 * s)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP ABC_TRANSPORT_EXPANSION_LARGE_BASICS) THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_ARITH `&0 < s ==> &0 < &128 * s`] THEN
  TRANS_TAC REAL_LE_TRANS `R pow 8` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 <= R pow 4 /\ &0 <= R pow 5` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `&128000 * R pow 4 * R` THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `&0 <= R pow 4 * (R - s)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `R pow 8 = R pow 3 * R pow 5 /\ R pow 4 * R = R pow 5`
   (fun th -> REWRITE_TAC[th]) THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]);;

let ABC_TRANSPORT_EXPANSION_LARGE_BASE_BOUND = prove
 (`!s R L k. &10 pow 6 <= s /\ s <= R /\ R pow 8 <= L /\ k <= 4
             ==> &1000 * s pow k <= L / (&128 * s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL ABC_TRANSPORT_EXPANSION_LARGE_LOG_OVERHEAD) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `a <= b ==> b <= c ==> a <= c`) THEN
  ASM_SMT_TAC[REAL_LE_LMUL; REAL_LE_TRANS; REAL_POW_MONO;
    REAL_POW_LE2]);;

let ABC_TRANSPORT_EXPANSION_LARGE_OVERHEAD_BOUND = prove
 (`!s R L k. &10 pow 6 <= s /\ s <= R /\ R pow 8 <= L /\ k <= 4
             ==> &1000 * s pow k <= exp(L / (&128 * s))`,
  ASM_SMT_TAC[ABC_TRANSPORT_EXPANSION_LARGE_BASE_BOUND;
    REAL_EXP_LE_X]);;

let ABC_TRANSPORT_EXPANSION_LARGE_INV_FACTS = prove
 (`!s R L. &10 pow 6 <= s /\ s <= R /\ R pow 8 <= L
           ==> &0 <= L * inv s /\ L * inv s <= L`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP ABC_TRANSPORT_EXPANSION_LARGE_BASICS) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LE_INV; REAL_LT_IMP_LE];
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    ASM_SMT_TAC[REAL_LE_LMUL; REAL_INV_LE_1]]);;

let ABC_TRANSPORT_EXPANSION_LARGE_LEAK_BUDGET = prove
 (`!s R L. &10 pow 6 <= s /\ s <= R /\ R pow 8 <= L
           ==> exp(L / (&128 * s)) pow 3 * abc_transport_expansion_strip s L <=
               exp(--L / (&64 * s))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL ABC_TRANSPORT_EXPANSION_LARGE_INV_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[abc_transport_expansion_strip; GSYM REAL_EXP_N;
    GSYM REAL_EXP_ADD; REAL_EXP_MONO_LE; real_div; REAL_INV_MUL] THEN
  ASM_REAL_ARITH_TAC);;

let ABC_TRANSPORT_EXPANSION_LARGE_CHARGE_BUDGET = prove
 (`!s R L. &10 pow 6 <= s /\ s <= R /\ R pow 8 <= L
           ==> exp(L / (&128 * s)) pow 3 / abc_transport_expansion_strip s L <=
               exp L`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL ABC_TRANSPORT_EXPANSION_LARGE_INV_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[abc_transport_expansion_strip; real_div; GSYM REAL_EXP_NEG;
    GSYM REAL_EXP_N; GSYM REAL_EXP_ADD; REAL_EXP_MONO_LE; REAL_INV_MUL] THEN
  ASM_REAL_ARITH_TAC);;

let ABC_TRANSPORT_EXPANSION_LARGE_OVERHEAD_ONE = prove
 (`!s R L. &10 pow 6 <= s /\ s <= R /\ R pow 8 <= L
           ==> &1000 <= exp(L / (&128 * s))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`s:real`; `R:real`; `L:real`; `0`]
         ABC_TRANSPORT_EXPANSION_LARGE_OVERHEAD_BOUND) THEN
  ASM_REWRITE_TAC[real_pow; REAL_MUL_RID; LE_0]);;

let ABC_TRANSPORT_EXPANSION_LARGE_WORD_BOUND = prove
 (`!s R L. &10 pow 6 <= s /\ s <= R /\ R pow 8 <= L
           ==> exp(s pow 2) <= exp(L / (&128 * s))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_EXP_MONO_LE] THEN
  MP_TAC(SPECL [`s:real`; `R:real`; `L:real`; `2`]
         ABC_TRANSPORT_EXPANSION_LARGE_BASE_BOUND) THEN
  ASM_SMT_TAC[REAL_POW_LE]);;

let ABC_TRANSPORT_EXPANSION_LARGE_STRIP_SUPPRESSES = prove
 (`!s R L. &10 pow 6 <= s /\ s <= R /\ R pow 8 <= L
           ==> abc_transport_expansion_strip s L * exp(L / (&128 * s)) <= &1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL ABC_TRANSPORT_EXPANSION_LARGE_INV_FACTS) THEN
  ASM_SMT_TAC[abc_transport_expansion_strip; REAL_EXP_ADD; REAL_EXP_0;
    REAL_EXP_MONO_LE; real_div; REAL_INV_MUL]);;

let ABC_TRANSPORT_EXPANSION_LARGE_OVERHEAD_LARGE = prove
 (`!s R L. &10 pow 6 <= s /\ s <= R /\ R pow 8 <= L
           ==> &1000 * R pow 4 <= exp(L / (&128 * s))`,
  REPEAT STRIP_TAC THEN TRANS_TAC REAL_LE_TRANS `L / (&128 * s)` THEN
  ASM_SMT_TAC[ABC_TRANSPORT_EXPANSION_LARGE_LOG_OVERHEAD; REAL_EXP_LE_X]);;

let ABC_TRANSPORT_EXPANSION_LARGE_SIGMA_SMALL = prove
 (`!s R L a sg.
        &10 pow 6 <= s /\ s <= R /\ R pow 8 <= L /\
        &0 < a /\ &1 / a <= R /\ sg <= &2 * abc_transport_expansion_strip s L
        ==> sg <= a / (&2 * s pow 3)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL ABC_TRANSPORT_EXPANSION_LARGE_BASICS) THEN
  MP_TAC(SPEC_ALL ABC_TRANSPORT_EXPANSION_LARGE_OVERHEAD_LARGE) THEN
  MP_TAC(SPEC_ALL ABC_TRANSPORT_EXPANSION_LARGE_STRIP_SUPPRESSES) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `st = abc_transport_expansion_strip s L` THEN
  ABBREV_TAC `ov = exp(L / (&128 * s))` THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < st` ASSUME_TAC THENL
   [EXPAND_TAC "st" THEN
     REWRITE_TAC[abc_transport_expansion_strip; REAL_EXP_POS_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= R * a` ASSUME_TAC THENL
   [UNDISCH_TAC `&1 / a <= R` THEN ASM_SIMP_TAC[REAL_LE_LDIV_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= s pow 3 /\ s pow 3 <= R pow 3 /\ &0 <= R pow 3`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_POW_LE; REAL_POW_LE2];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_LT_MUL; REAL_POW_LT;
               REAL_ARITH `&0 < &2`] THEN
  SUBGOAL_THEN `sg * s pow 3 <= (&2 * st) * s pow 3` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `st * s pow 3 <= st * R pow 3` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
  SUBGOAL_THEN
    `(st * R pow 3) * &1 <= (st * R pow 3) * (R * a)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LE_MUL; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(st * a) * (&1000 * R pow 4) <= (st * a) * ov` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LE_MUL; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `a * (st * ov) <= a * &1` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
  ASM_SMT_TAC[]);;

let ABC_TRANSPORT_EXPANSION_LARGE_OFFSETS = prove
 (`!s R L X sg.
        &10 pow 6 <= s /\ s <= R /\ R pow 8 <= L /\
        L <= X /\ abc_transport_expansion_strip s X <= sg
        ==> (&12 * s pow 2) / sg pow 2 <= exp(X / &4)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL ABC_TRANSPORT_EXPANSION_LARGE_BASICS) THEN
  MP_TAC(SPECL [`s:real`; `R:real`; `L:real`; `2`]
         ABC_TRANSPORT_EXPANSION_LARGE_OVERHEAD_BOUND) THEN
  ASM_REWRITE_TAC[ARITH] THEN REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `exp(L / (&128 * s)) *
    inv(abc_transport_expansion_strip s X pow 2)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[real_div; REAL_LE_MUL2; REAL_LE_INV; REAL_LE_INV2; REAL_POW_LT;
     REAL_POW_LE2; abc_transport_expansion_strip; REAL_EXP_POS_LT];
    ALL_TAC] THEN
  REWRITE_TAC[abc_transport_expansion_strip; GSYM REAL_EXP_N;
              GSYM REAL_EXP_NEG; GSYM REAL_EXP_ADD; REAL_EXP_MONO_LE] THEN
  SUBGOAL_THEN `&0 <= X * inv s /\ X * inv s <= X /\ L * inv s <= X * inv s`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[REAL_LE_MUL; REAL_LE_INV];
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC; MATCH_MP_TAC REAL_INV_LE_1 THEN ASM_REWRITE_TAC[]];
      ASM_SIMP_TAC[REAL_LE_RMUL; REAL_LE_INV; REAL_LT_IMP_LE]];
    ALL_TAC] THEN
  REWRITE_TAC[real_div; REAL_INV_MUL] THEN ASM_REAL_ARITH_TAC);;

let ABC_TRANSPORT_EXPANSION_LARGE_LEAKAGE = prove
 (`!s R L a X sg N.
        &10 pow 6 <= s /\ s <= R /\ R pow 8 <= L /\
        &0 < a /\ &1 / a <= R /\ abc_transport_expansion_strip s X <= sg /\
        N <= exp(s pow 2)
        ==> N * abc_transport_expansion_fee s a X sg +
            abc_transport_expansion_strip s X <=
            exp(L / (&128 * s)) pow 2 * sg`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL ABC_TRANSPORT_EXPANSION_LARGE_BASICS) THEN
  MP_TAC(SPEC_ALL ABC_TRANSPORT_EXPANSION_LARGE_OVERHEAD_LARGE) THEN
  MP_TAC(SPEC_ALL ABC_TRANSPORT_EXPANSION_LARGE_WORD_BOUND) THEN
  ASM_REWRITE_TAC[abc_transport_expansion_fee] THEN
  SUBGOAL_THEN `&0 < abc_transport_expansion_strip s X` MP_TAC THENL
   [REWRITE_TAC[abc_transport_expansion_strip; REAL_EXP_POS_LT]; ALL_TAC] THEN
  ABBREV_TAC `st = abc_transport_expansion_strip s X` THEN
  ABBREV_TAC `ov = exp(L / (&128 * s))` THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= R pow 4 /\ &0 <= s pow 3 /\ s pow 3 <= R pow 3 /\
                &0 <= R pow 3 /\ inv a <= R /\ &0 <= inv a`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_POW_LE_1; REAL_POW_LE2; REAL_LE_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= ((&10 * s pow 3) * sg) / a` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `((&10 * s pow 3) * sg) / a <= &10 * R pow 4 * sg` ASSUME_TAC
  THENL
   [REWRITE_TAC[real_div] THEN
    SUBGOAL_THEN `(s pow 3 * sg) * inv a <= (R pow 3 * sg) * R` MP_TAC THENL
     [ASM_SMT_TAC[REAL_LE_MUL2; REAL_LE_MUL];
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `N * ((st + ((&10 * s pow 3) * sg) / a) + st) <=
    ov * ((st + ((&10 * s pow 3) * sg) / a) + st)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ov * ((&3 + &10 * R pow 4) * sg) <= ov * (ov * sg)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_RMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ov * (&3 * st + ((&10 * s pow 3) * sg) / a) <=
    ov * ((&3 + &10 * R pow 4) * sg)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `st <= ov * st` ASSUME_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let ABC_TRANSPORT_EXPANSION_LARGE_CHARGE_LE = prove
 (`!s R L X sg q m nu.
        &10 pow 6 <= s /\ s <= R /\ R pow 8 <= L /\
        L <= X /\ abc_transport_expansion_strip s X <= sg /\
        &0 <= q /\ &0 <= m /\ &0 <= nu /\
        m <= (&12 * s pow 2) / sg pow 2 /\ nu <= sg * q
        ==> abc_transport_expansion_charge X m nu <=
            exp(L / (&128 * s)) * q * (X / sg)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL ABC_TRANSPORT_EXPANSION_LARGE_OFFSETS) THEN
  MP_TAC(SPEC_ALL ABC_TRANSPORT_EXPANSION_LARGE_BASICS) THEN
  MP_TAC(SPECL [`s:real`; `R:real`; `L:real`; `2`]
         ABC_TRANSPORT_EXPANSION_LARGE_OVERHEAD_BOUND) THEN
  ASM_REWRITE_TAC[ARITH] THEN
  SUBGOAL_THEN `&0 < abc_transport_expansion_strip s X` MP_TAC THENL
   [REWRITE_TAC[abc_transport_expansion_strip; REAL_EXP_POS_LT]; ALL_TAC] THEN
  ABBREV_TAC `ov = exp(L / (&128 * s))` THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < sg /\ &2 <= X` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `m <= exp(&2 * X)` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_TRANS; REAL_EXP_MONO_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `lib_rlog((&2 + m) + exp(&2 * X)) <= &3 * X` ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < (&2 + m) + exp(&2 * X)` ASSUME_TAC THENL
     [MP_TAC(SPEC `&2 * X` REAL_EXP_POS_LT) THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[LIB_RLOG_POS] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM LOG_EXP] THEN
    MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `exp(&3 * X) = exp X * exp(&2 * X)` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    UNDISCH_TAC `m <= exp(&2 * X)` THEN
    MP_TAC(SPEC `X:real` REAL_EXP_LE_X) THEN
    MP_TAC(SPEC `&2 * X` REAL_EXP_LE_X) THEN
    MP_TAC(SPEC `&2 * X` REAL_EXP_POS_LT) THEN
    SPEC_TAC(`exp(&2 * X)`,`e2:real`) THEN SPEC_TAC(`exp X`,`e1:real`) THEN
    REPEAT STRIP_TAC THEN TRANS_TAC REAL_LE_TRANS `&3 * e2` THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[abc_transport_expansion_charge] THEN
  TRANS_TAC REAL_LE_TRANS `((&10 * m) * nu) * (&3 * X)` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LE_LMUL; REAL_LE_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `m * nu <= ((&12 * s pow 2) / sg pow 2) * (sg * q)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `((&12 * s pow 2) / sg pow 2) * (sg * q) = (&12 * s pow 2) * q / sg`
  SUBST_ALL_TAC THENL
   [UNDISCH_TAC `&0 < sg` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= q * (X / sg) /\ &0 <= s pow 2` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL; REAL_LE_DIV; REAL_POW_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(&360 * s pow 2) * (q * (X / sg)) <= ov * (q * (X / sg))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(m * nu) * X <= ((&12 * s pow 2) * q / sg) * X` ASSUME_TAC
  THENL [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SMT_TAC[]);;

let ABC_TRANSPORT_EXPANSION_LARGE_FUNDED = prove
 (`!s R L a X Y w.
        &10 pow 6 <= s /\ s <= R /\ R pow 8 <= L /\
        &0 < a /\ &1 / a <= R /\ L <= X /\ X <= Y /\ w = sqrt(X / Y)
        ==> abc_transport_expansion_funded s a X
              (abc_transport_expansion_strip s X +
               abc_transport_expansion_strip s L * w)
              (exp(L / (&128 * s)) pow 2 *
               (Y / abc_transport_expansion_strip s L) * w)
              (exp(L / (&128 * s)) pow 2 *
               (abc_transport_expansion_strip s X +
                abc_transport_expansion_strip s L * w))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  ABBREV_TAC `w = sqrt(X / Y)` THEN
  MP_TAC(SPEC_ALL ABC_TRANSPORT_EXPANSION_LARGE_BASICS) THEN
  MP_TAC(SPEC_ALL ABC_TRANSPORT_EXPANSION_LARGE_OVERHEAD_ONE) THEN
  MP_TAC(SPEC_ALL ABC_TRANSPORT_EXPANSION_LARGE_STRIP_SUPPRESSES) THEN
  MP_TAC(SPEC_ALL ABC_TRANSPORT_EXPANSION_LARGE_WORD_BOUND) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < abc_transport_expansion_strip s X /\
                &0 < abc_transport_expansion_strip s L /\
                abc_transport_expansion_strip s X <=
                abc_transport_expansion_strip s L`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[abc_transport_expansion_strip; REAL_EXP_POS_LT;
     REAL_EXP_MONO_LE; real_div; REAL_LE_RMUL;
     REAL_LE_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < Y /\ &0 <= X` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= w /\ w <= &1 /\ Y * w pow 2 = X` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SQRT_POS_LE THEN ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE];
      ASM_SMT_TAC[SQRT_1; SQRT_MONO_LE; REAL_LE_LDIV_EQ];
      ASM_SIMP_TAC[SQRT_POW_2; REAL_LE_DIV; REAL_LT_IMP_LE] THEN
      UNDISCH_TAC `&0 < Y` THEN CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  ABBREV_TAC `stX = abc_transport_expansion_strip s X` THEN
  ABBREV_TAC `stL = abc_transport_expansion_strip s L` THEN
  ABBREV_TAC `ov = exp(L / (&128 * s))` THEN
  ABBREV_TAC `sg = stX + stL * w` THEN
  SUBGOAL_THEN `stX <= sg /\ stL * w <= sg /\ sg <= &2 * stL /\ &0 < sg`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "sg" THEN
    SUBGOAL_THEN `&0 <= stL * w /\ stL * w <= stL` MP_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
        GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[abc_transport_expansion_funded] THEN REPEAT CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `R pow 8` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `R pow 4` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_MONO THEN CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC; ARITH_TAC]];
    ASM_REWRITE_TAC[];
    ASM_MESON_TAC[ABC_TRANSPORT_EXPANSION_LARGE_SIGMA_SMALL];
    SUBGOAL_THEN `stL * &1000 <= stL * ov` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    ASM_MESON_TAC[ABC_TRANSPORT_EXPANSION_LARGE_OFFSETS];
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN
    MP_TAC(SPEC_ALL ABC_TRANSPORT_EXPANSION_LARGE_CHARGE_LE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `X / sg <= (Y / stL) * w` ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
      TRANS_TAC REAL_LE_TRANS `((Y / stL) * w) * (stL * w)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_EQ_IMP_LE THEN
        UNDISCH_TAC `Y * w pow 2 = X` THEN UNDISCH_TAC `&0 < stL` THEN
        CONV_TAC REAL_FIELD;
        ASM_SMT_TAC[REAL_LE_LMUL; REAL_LE_MUL; REAL_LE_DIV]];
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `N * (ov * q * (Y / stL) * w)` THEN CONJ_TAC THENL
     [ASM_SMT_TAC[REAL_LE_LMUL; REAL_LE_TRANS];
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `ov * (ov * q * (Y / stL) * w)` THEN ASM_SMT_TAC[REAL_LE_RMUL;
      REAL_LE_MUL; REAL_LE_DIV];
    ASM_SMT_TAC[ABC_TRANSPORT_EXPANSION_LARGE_LEAKAGE]]);;

let ABC_TRANSPORT_EXPANSION_LARGE_LEVEL = prove
 (`!s R L. &10 pow 6 <= s /\ s <= R /\ R pow 8 <= L
           ==> (!i. L <= abc_transport_expansion_level s L i) /\
               (!i j. i <= j
                      ==> abc_transport_expansion_level s L i <=
                          abc_transport_expansion_level s L j) /\
               abc_transport_expansion_level s L 0 = L`,
  ASM_SMT_TAC[ABC_TRANSPORT_EXPANSION_LARGE_BASICS; REAL_LE_DIV;
    abc_transport_expansion_level; real_pow; REAL_MUL_LID; REAL_LE_RMUL;
    REAL_POW_MONO]);;

let ABC_TRANSPORT_EXPANSION_SUM_LT_SUC = prove
 (`!f j. sum {i | i < SUC j} f = sum {i | i < j} f + f j`,
  REWRITE_TAC[SUM_CLAUSES_NUMSEG_LT]);;

let ABC_TRANSPORT_EXPANSION_LARGE_STRIP_STEP = prove
 (`!s R L i. &10 pow 6 <= s /\ s <= R /\ R pow 8 <= L
             ==> &2 * abc_transport_expansion_strip s
                        (abc_transport_expansion_level s L (i + 1)) <=
                 abc_transport_expansion_strip s
                   (abc_transport_expansion_level s L i)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP ABC_TRANSPORT_EXPANSION_LARGE_BASICS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP ABC_TRANSPORT_EXPANSION_LARGE_LEVEL) THEN
  MP_TAC(SPECL [`s:real`; `R:real`; `L:real`; `2`]
         ABC_TRANSPORT_EXPANSION_LARGE_BASE_BOUND) THEN
  ASM_REWRITE_TAC[ARITH] THEN DISCH_TAC THEN
  REWRITE_TAC[ABC_TRANSPORT_EXPANSION_LEVEL_SUCC] THEN
  ABBREV_TAC `X = abc_transport_expansion_level s L i` THEN
  SUBGOAL_THEN `&128 * s pow 2 <= X` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `L:real` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_MESON_TAC[]] THEN
    UNDISCH_TAC `&1000 * s pow 2 <= L / (&128 * s)` THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_ARITH `&0 < s ==> &0 < &128 * s`] THEN
    MP_TAC(SPECL [`s:real`; `2`] REAL_POW_LE) THEN
    SUBGOAL_THEN `&1 * s pow 2 <= s * s pow 2` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&128 <= X * inv s pow 2` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `(&128 * s pow 2) * inv s pow 2` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_EQ_IMP_LE THEN UNDISCH_TAC `&0 < s` THEN
      CONV_TAC REAL_FIELD;
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_POW_LE; REAL_LE_INV;
                                                  REAL_LT_IMP_LE]];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `exp(&1) * abc_transport_expansion_strip s ((&1 + &1
    / (&8 * s)) * X)` THEN
  ASM_SMT_TAC[REAL_LE_RMUL; abc_transport_expansion_strip; REAL_EXP_POS_LE;
    REAL_EXP_LE_X; REAL_EXP_ADD; REAL_EXP_MONO_LE; real_div; REAL_INV_MUL]);;

let ABC_TRANSPORT_EXPANSION_LARGE_SUM_STRIP = prove
 (`!s R L j. &10 pow 6 <= s /\ s <= R /\ R pow 8 <= L
             ==> sum {i | i < j}
                   (\i. abc_transport_expansion_strip s
                          (abc_transport_expansion_level s L i)) <=
                 &2 * abc_transport_expansion_strip s L`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP ABC_TRANSPORT_EXPANSION_LARGE_LEVEL) THEN
  SUBGOAL_THEN
   `!j. sum {i | i < j}
          (\i. abc_transport_expansion_strip s
                 (abc_transport_expansion_level s L i)) +
        &2 * abc_transport_expansion_strip s
               (abc_transport_expansion_level s L j) <=
        &2 * abc_transport_expansion_strip s L`
  (fun th -> MP_TAC(SPEC `j:num` th)) THENL
   [INDUCT_TAC THENL
     [ASM_REWRITE_TAC[LT; EMPTY_GSPEC; SUM_CLAUSES] THEN REAL_ARITH_TAC;
      ASM_SMT_TAC[ABC_TRANSPORT_EXPANSION_SUM_LT_SUC;
        ABC_TRANSPORT_EXPANSION_LARGE_STRIP_STEP]];
    ASM_SMT_TAC[REAL_EXP_POS_LE; abc_transport_expansion_strip]]);;

let ABC_TRANSPORT_EXPANSION_LARGE_SQRT_STEP = prove
 (`!s R L Y i. &10 pow 6 <= s /\ s <= R /\ R pow 8 <= L /\ &0 < Y
               ==> sqrt(abc_transport_expansion_level s L i / Y) <=
                   &32 * s * sqrt(abc_transport_expansion_level s L (i + 1) /
                     Y) -
                   &32 * s * sqrt(abc_transport_expansion_level s L i / Y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL ABC_TRANSPORT_EXPANSION_LARGE_BASICS) THEN
  MP_TAC(SPEC_ALL ABC_TRANSPORT_EXPANSION_LARGE_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[ABC_TRANSPORT_EXPANSION_LEVEL_SUCC] THEN
  SUBGOAL_THEN
   `((&1 + &1 / (&8 * s)) * abc_transport_expansion_level s L i) / Y =
    (&1 + &1 / (&8 * s)) * (abc_transport_expansion_level s L i / Y)`
  SUBST1_TAC THENL [REWRITE_TAC[real_div; REAL_MUL_ASSOC]; ALL_TAC] THEN
  REWRITE_TAC[SQRT_MUL] THEN
  ABBREV_TAC `z = sqrt(abc_transport_expansion_level s L i / Y)` THEN
  SUBGOAL_THEN `&0 <= z` ASSUME_TAC THENL
   [ASM_SMT_TAC[SQRT_POS_LE; REAL_LE_DIV];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 + inv(&32 * s) <= sqrt(&1 + &1 / (&8 * s))` ASSUME_TAC
  THENL
   [MATCH_MP_TAC REAL_LE_RSQRT THEN
    REWRITE_TAC[real_div; REAL_INV_MUL; REAL_MUL_LID] THEN
    SUBGOAL_THEN `&0 <= inv s /\ inv s <= &1` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_INV; REAL_LT_IMP_LE; REAL_INV_LE_1]; ALL_TAC] THEN
    SUBGOAL_THEN `inv s * inv s <= inv s` MP_TAC THENL
     [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[REAL_POW_2] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= &32 * s * sqrt(&1 + &1 / (&8 * s)) - &32 * s`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `&32 * s * (&1 + inv(&32 * s)) - &32 * s` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_EQ_IMP_LE THEN UNDISCH_TAC `&0 < s` THEN
      CONV_TAC REAL_FIELD;
      MATCH_MP_TAC(REAL_ARITH `a <= b ==> a - c <= b - c`) THEN
      ASM_SMT_TAC[REAL_LE_LMUL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 * z <= (&32 * s * sqrt(&1 + &1 / (&8 * s)) - &32 * s) * z`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]; REAL_ARITH_TAC]);;

let ABC_TRANSPORT_EXPANSION_LARGE_SUM_SQRT = prove
 (`!s R L j. &10 pow 6 <= s /\ s <= R /\ R pow 8 <= L
             ==> sum {i | i < j}
                   (\i. sqrt(abc_transport_expansion_level s L i /
                             abc_transport_expansion_level s L j)) <=
                 &32 * s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP ABC_TRANSPORT_EXPANSION_LARGE_BASICS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP ABC_TRANSPORT_EXPANSION_LARGE_LEVEL) THEN
  ABBREV_TAC `Y = abc_transport_expansion_level s L j` THEN
  SUBGOAL_THEN
   `!k. sum {i | i < k}
          (\i. sqrt(abc_transport_expansion_level s L i / Y)) <=
        &32 * s * sqrt(abc_transport_expansion_level s L k / Y) -
        &32 * s * sqrt(L / Y)`
  (MP_TAC o SPEC `j:num`) THENL
   [INDUCT_TAC THENL
     [ASM_REWRITE_TAC[LT; EMPTY_GSPEC; SUM_CLAUSES] THEN REAL_ARITH_TAC;
      ASM_SMT_TAC[ABC_TRANSPORT_EXPANSION_SUM_LT_SUC;
        ABC_TRANSPORT_EXPANSION_LARGE_SQRT_STEP]];
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_DIV_REFL; SQRT_1; SQRT_POS_LE; REAL_LE_DIV;
    REAL_LE_MUL]);;

let ABC_TRANSPORT_EXPANSION_SCHEDULED_WITH_LOWER_BOUND = prove
 (`!s a R L j.
        &10 pow 6 <= s /\ &0 < a /\ s <= R /\ &1 / a <= R /\ R pow 8 <= L
        ==> abc_transport_expansion_scheduled_with_lower_bound s a L j`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&10 pow 6 <= s /\ s <= R /\ R pow 8 <= L` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP ABC_TRANSPORT_EXPANSION_LARGE_BASICS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP ABC_TRANSPORT_EXPANSION_LARGE_LEVEL) THEN
  REWRITE_TAC[abc_transport_expansion_scheduled_with_lower_bound;
              abc_transport_expansion_path_budgets] THEN
  ABBREV_TAC `Y = abc_transport_expansion_level s L j` THEN
  ABBREV_TAC `ov = exp(L / (&128 * s))` THEN
  ABBREV_TAC `stL = abc_transport_expansion_strip s L` THEN
  EXISTS_TAC `\i. abc_transport_expansion_strip s
                    (abc_transport_expansion_level s L i) +
                  stL * sqrt(abc_transport_expansion_level s L i / Y)` THEN
  EXISTS_TAC `\i. ov pow 2 * (Y / stL) *
                  sqrt(abc_transport_expansion_level s L i / Y)` THEN
  EXISTS_TAC `\i. ov pow 2 *
                  (abc_transport_expansion_strip s
                     (abc_transport_expansion_level s L i) +
                   stL * sqrt(abc_transport_expansion_level s L i / Y))` THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 < stL` ASSUME_TAC THENL
   [EXPAND_TAC "stL" THEN
    REWRITE_TAC[abc_transport_expansion_strip; REAL_EXP_POS_LT];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[abc_transport_expansion_strip; REAL_EXP_POS_LT];
    ASM_SMT_TAC[ABC_TRANSPORT_EXPANSION_LARGE_FUNDED; LT_IMP_LE];
    REWRITE_TAC[SUM_LMUL] THEN
    MP_TAC(SPEC_ALL ABC_TRANSPORT_EXPANSION_LARGE_SUM_SQRT) THEN
    MP_TAC(SPECL [`s:real`; `R:real`; `L:real`; `1`]
           ABC_TRANSPORT_EXPANSION_LARGE_OVERHEAD_BOUND) THEN
    MP_TAC(SPEC_ALL ABC_TRANSPORT_EXPANSION_LARGE_CHARGE_BUDGET) THEN
    ASM_REWRITE_TAC[ARITH; REAL_POW_1] THEN REPEAT STRIP_TAC THEN
    ABBREV_TAC `sw = sum {i | i < j}
                  (\i. sqrt(abc_transport_expansion_level s L i / Y))` THEN
    TRANS_TAC REAL_LE_TRANS `(ov pow 2 * (Y / stL)) * ov` THEN CONJ_TAC THENL
     [ASM_SMT_TAC[REAL_MUL_ASSOC; REAL_LE_LMUL; REAL_LE_POW_2;
        REAL_LE_DIV];
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `Y * (ov pow 3 / stL)` THEN ASM_SMT_TAC[REAL_LE_LMUL];
    SIMP_TAC[SUM_LMUL; SUM_ADD; FINITE_NUMSEG_LT] THEN
    MP_TAC(SPEC_ALL ABC_TRANSPORT_EXPANSION_LARGE_SUM_SQRT) THEN
    MP_TAC(SPEC_ALL ABC_TRANSPORT_EXPANSION_LARGE_SUM_STRIP) THEN
    MP_TAC(SPECL [`s:real`; `R:real`; `L:real`; `1`]
           ABC_TRANSPORT_EXPANSION_LARGE_OVERHEAD_BOUND) THEN
    MP_TAC(SPEC_ALL ABC_TRANSPORT_EXPANSION_LARGE_LEAK_BUDGET) THEN
    ASM_REWRITE_TAC[ARITH; REAL_POW_1] THEN REPEAT STRIP_TAC THEN
    ABBREV_TAC `sw = sum {i | i < j}
                  (\i. sqrt(abc_transport_expansion_level s L i / Y))` THEN
    ABBREV_TAC `ss = sum {i | i < j}
                  (\i. abc_transport_expansion_strip s
                         (abc_transport_expansion_level s L i))` THEN
    TRANS_TAC REAL_LE_TRANS `ov pow 2 * (ov * stL)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
      SUBGOAL_THEN `stL * sw <= stL * (&32 * s)` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
        ALL_TAC] THEN
      SUBGOAL_THEN `(&2 + &32 * s) * stL <= ov * stL` MP_TAC THENL
       [ASM_SMT_TAC[REAL_LE_RMUL];
        ASM_REAL_ARITH_TAC];
      ASM_SMT_TAC[]]]);;

let ABC_TRANSPORT_EXPANSION_SCHEDULED = prove
 (`!s a R L j.
        &10 pow 6 <= s /\ &0 < a /\ s <= R /\ &1 / a <= R /\ R pow 8 <= L
        ==> abc_transport_expansion_scheduled s a L j`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o
    MATCH_MP ABC_TRANSPORT_EXPANSION_SCHEDULED_WITH_LOWER_BOUND) THEN
  ASM_SMT_TAC[abc_transport_expansion_scheduled;
    abc_transport_expansion_scheduled_with_lower_bound]);;
