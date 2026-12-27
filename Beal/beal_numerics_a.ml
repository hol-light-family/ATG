(* ========================================================================= *)
(* Rational interval arithmetic for closed real terms, first part: the       *)
(* lemmas.                                                                   *)
(*                                                                           *)
(* The interface of the tool, with examples, is described in the header of   *)
(* Beal/beal_numerics.ml; the rules that use these lemmas are in             *)
(* Beal/beal_numerics_b.ml.                                                  *)
(*                                                                           *)
(* Contents.                                                                 *)
(* Part 1. BEAL_NUM_EXP_SERIES: for 0 <= z <= 1 the partial sums of the      *)
(*   exponential series are below exp z, and exp z is below the n-th sum     *)
(*   plus 2 z^n / n!. BEAL_NUM_EXP_QUAD: exp r <= 1 + r + r^2 on [0,1].      *)
(* Part 2. The fixed-point evaluation of the series on natural numbers:      *)
(*   the invariant beal_num_exp_inv (the only constant defined here), its    *)
(*   start BEAL_NUM_EXP_INIT, one term BEAL_NUM_EXP_STEP, the end            *)
(*   BEAL_NUM_EXP_FINAL.                                                     *)
(* Part 3. Squaring, negative arguments, widening by a few units, and the    *)
(*   passage from dyadic points to an interval of arguments.                 *)
(* Part 4. The logarithm from one enclosure of exp at a guess                *)
(*   (BEAL_NUM_LOG_LEMMA) and the logarithms of powers of two.               *)
(* Part 5. The interval rules of the arithmetic operations (BEAL_NUM_IV_..): *)
(*   -- + - max min abs, the nine sign patterns of *, inv, pow, sqrt and     *)
(*   root from powers of the bounds, rpow, and the final comparisons.        *)
(*                                                                           *)
(* Inputs: Multivariate (REAL_TAYLOR_MVT_POS, E_APPROX_32, the theory of     *)
(* exp, log, sqrt, root, rpow) through Beal/pbeal_prelude.ml.                *)
(* Priority: num (real quantities are annotated).                            *)
(* ========================================================================= *)
(* Pruned for this repository: 74 of the 92 theorems of this file are kept.  *)

needs "Beal/pbeal_prelude.ml";;

prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Part 1. The exponential series with a remainder, 0 <= z <= 1.             *)
(* ------------------------------------------------------------------------- *)

let BEAL_NUM_EXP_LAGRANGE = prove
 (`!n z. &0 < z
         ==> ?t. &0 < t /\ t < z /\
                 exp z = sum(0..n) (\k. z pow k / &(FACT k)) +
                         exp t * z pow (n + 1) / &(FACT(n + 1))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\(i:num). exp`; `&0`; `z:real`; `n:num`]
    REAL_TAYLOR_MVT_POS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[HAS_REAL_DERIVATIVE_ATREAL_WITHIN; HAS_REAL_DERIVATIVE_EXP];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_EXP_0; REAL_SUB_RZERO; REAL_MUL_LID; IN_REAL_INTERVAL] THEN
  MESON_TAC[]);;

let BEAL_NUM_EXP1_LT_3 = prove
 (`exp(&1) < &3`,
  ASM_SMT_TAC[E_APPROX_32]);;

let BEAL_NUM_EXP_SERIES_0 = prove
 (`!n. sum(0..n) (\k. &0 pow k / &(FACT k)) = &1`,
  GEN_TAC THEN SIMP_TAC[SUM_CLAUSES_LEFT; LE_0] THEN
  ASM_SMT_TAC[SUM_EQ_0_NUMSEG; REAL_POW_ZERO]);;

let BEAL_NUM_EXP_SERIES_AUX = prove
 (`!n z. &0 <= z /\ z <= &1
         ==> sum(0..n) (\k. z pow k / &(FACT k)) <= exp z /\
             exp z <= sum(0..n) (\k. z pow k / &(FACT k)) +
                      &3 * z pow (n + 1) / &(FACT(n + 1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `z = &0` THENL
   [ASM_REWRITE_TAC[BEAL_NUM_EXP_SERIES_0; REAL_EXP_0] THEN
    ASM_SMT_TAC[REAL_POW_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < z` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_NUM_EXP_LAGRANGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:real` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[REAL_LE_ADDR; REAL_LE_LADD] THEN
  SUBGOAL_THEN `&0 <= z pow (n + 1) / &(FACT(n + 1))` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN ASM_SIMP_TAC[REAL_POW_LE; REAL_POS];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LE];
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
    TRANS_TAC REAL_LE_TRANS `exp(&1)` THEN
    ASM_SMT_TAC[REAL_EXP_MONO_LE; BEAL_NUM_EXP1_LT_3]]);;

let BEAL_NUM_EXP_SERIES = prove
 (`!n z. &0 <= z /\ z <= &1
         ==> sum(0..n) (\k. z pow k / &(FACT k)) <= exp z /\
             exp z <= sum(0..n) (\k. z pow k / &(FACT k)) +
                      &2 * z pow n / &(FACT n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_NUM_EXP_SERIES_AUX] THEN
  STRUCT_CASES_TAC(SPEC `n:num` num_CASES) THENL
   [REWRITE_TAC[SUM_SING_NUMSEG; real_pow; FACT; REAL_DIV_1] THEN
    MP_TAC(SPECL [`z:real`; `&1`] REAL_EXP_MONO_LE) THEN
    MP_TAC BEAL_NUM_EXP1_LT_3 THEN ASM_REAL_ARITH_TAC;
    ASM_SMT_TAC[BEAL_NUM_EXP_SERIES_AUX; SUM_CLAUSES_NUMSEG; ADD1]]);;

(* exp r <= 1 + r + r^2 on [0,1] *)

let BEAL_NUM_EXP_QUAD = prove
 (`!r. &0 <= r /\ r <= &1 ==> exp r <= &1 + r + r pow 2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`3`; `r:real`] BEAL_NUM_EXP_SERIES) THEN
  ASM_REWRITE_TAC[] THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_SUM_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  REWRITE_TAC[CONJUNCT1 real_pow; REAL_POW_1; REAL_DIV_1] THEN
  MATCH_MP_TAC(REAL_ARITH
   `r3 <= r2
    ==> e <= (&1 + r + r2 / &2 + r3 / &6) + &2 * r3 / &6
        ==> e <= &1 + r + r2`) THEN
  ASM_SMT_TAC[REAL_LE_RMUL]);;

(* ------------------------------------------------------------------------- *)
(* Part 2. The steps of the fixed-point evaluation of the series. All        *)
(* quantities are natural numbers: z = zn/dz is the argument (zn <= dz), d   *)
(* the working denominator; the term z^j/j! lies between tl/d and (tl+e)/d   *)
(* and the partial sum between sl/d and (sl+f)/d. Only the lower numerators  *)
(* are computed (one multiplication and one division with remainder for      *)
(* each term); the errors e, f are known in advance (e = 2 and f = 2 j       *)
(* after the first step).                                                    *)
(* ------------------------------------------------------------------------- *)

let beal_num_exp_inv = new_definition
 `beal_num_exp_inv (j:num) (z:num) (dz:num) (d:num) (tl:num) (e:num)
                   (sl:num) (f:num) <=>
        &tl / &d <= (&z / &dz) pow j / &(FACT j) /\
        (&z / &dz) pow j / &(FACT j) <= (&tl + &e) / &d /\
        &sl / &d <= sum(0..j) (\k. (&z / &dz) pow k / &(FACT k)) /\
        sum(0..j) (\k. (&z / &dz) pow k / &(FACT k)) <= (&sl + &f) / &d`;;

let BEAL_NUM_EXP_INIT = prove
 (`!dz z d. ~(d = 0) ==> beal_num_exp_inv 0 z dz d d 0 d 0`,
  ASM_SMT_TAC[beal_num_exp_inv; SUM_SING_NUMSEG; REAL_DIV_REFL]);;

let BEAL_NUM_EXP_STEP_LO = prove
 (`!d dz s z tl tl'.
        &0 < d /\ &0 < dz /\ &0 < s /\ tl' * (s * dz) <= z * tl
        ==> tl' / d <= tl / d * (z / dz) / s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `tl / d * (z / dz) / s = ((z * tl) / (s * dz)) / d`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < d` THEN UNDISCH_TAC `&0 < dz` THEN
    UNDISCH_TAC `&0 < s` THEN CONV_TAC REAL_FIELD;
    ASM_SIMP_TAC[REAL_LE_DIV2_EQ; REAL_LE_RDIV_EQ; REAL_LT_MUL]]);;

let BEAL_NUM_EXP_STEP_HI = prove
 (`!d dz s z tu tu'.
        &0 < d /\ &0 < dz /\ &0 < s /\ z * tu <= tu' * (s * dz)
        ==> tu / d * (z / dz) / s <= tu' / d`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `tu / d * (z / dz) / s = ((z * tu) / (s * dz)) / d`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < d` THEN UNDISCH_TAC `&0 < dz` THEN
    UNDISCH_TAC `&0 < s` THEN CONV_TAC REAL_FIELD;
    ASM_SIMP_TAC[REAL_LE_DIV2_EQ; REAL_LE_LDIV_EQ; REAL_LT_MUL]]);;

let BEAL_NUM_EXP_STEP = prove
 (`!j dz z d tl sl e f jd ml pl r tl' sl' f'.
        e <= SUC j /\ f + 2 = f'
        ==> (~(dz = 0) /\ ~(d = 0) /\ z <= dz) /\
            beal_num_exp_inv j z dz d tl e sl f /\
            SUC j * dz = jd /\ z * tl = ml /\ tl' * jd = pl /\
            pl + r = ml /\ r < jd /\ sl + tl' = sl'
            ==> beal_num_exp_inv (SUC j) z dz d tl' 2 sl' f'`,
  REWRITE_TAC[beal_num_exp_inv] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o
    check (is_var o rand o concl))) THEN
  REWRITE_TAC[SUM_CLAUSES_NUMSEG; LE_0] THEN
  SUBGOAL_THEN
   `(&z / &dz) pow (SUC j) / &(FACT(SUC j)) =
    (&z / &dz) pow j / &(FACT j) * (&z / &dz) / &(SUC j)`
  SUBST1_TAC THENL
   [REWRITE_TAC[real_pow; FACT; GSYM REAL_OF_NUM_MUL] THEN
    SUBGOAL_THEN `~(&(SUC j) = &0) /\ ~(&(FACT j) = &0)` MP_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_EQ; NOT_SUC; FACT_NZ]; CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &d /\ &0 < &dz /\ &0 < &(SUC j)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `&tl' * &(SUC j) * &dz <= &z * &tl /\
    &z * (&tl + &e) <= (&tl' + &2) * &(SUC j) * &dz`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `&tl' * &(SUC j) * &dz + &r = &z * &tl /\
      &r <= &(SUC j) * &dz /\ &z * &e <= &dz * &(SUC j)`
    MP_TAC THENL
     [ALL_TAC; MP_TAC(SPEC `r:num` REAL_POS) THEN REAL_ARITH_TAC] THEN
    ASM_SMT_TAC[REAL_OF_NUM_MUL; REAL_OF_NUM_ADD; REAL_OF_NUM_LE; LE_MULT2];
    ALL_TAC] THEN
  ABBREV_TAC `t = (&z / &dz) pow j / &(FACT j)` THEN
  ABBREV_TAC `a = (&z / &dz) / &(SUC j)` THEN
  SUBGOAL_THEN `&0 <= a` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_DIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&tl' / &d <= &tl / &d * a /\ (&tl + &e) / &d * a <= (&tl' + &2) / &d`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_NUM_EXP_STEP_LO; BEAL_NUM_EXP_STEP_HI];
    ALL_TAC] THEN
  SUBGOAL_THEN `&tl / &d * a <= t * a /\ t * a <= (&tl + &e) / &d * a`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[]);;

let BEAL_NUM_EXP_FINAL = prove
 (`!j dz z d tl sl e f sl' su'.
        (~(dz = 0) /\ ~(d = 0) /\ z <= dz) /\
        beal_num_exp_inv j z dz d tl e sl f /\
        sl' <= sl /\ sl + f + 2 * (tl + e) <= su'
        ==> &sl' / &d <= exp(&z / &dz) /\ exp(&z / &dz) <= &su' / &d`,
  REWRITE_TAC[beal_num_exp_inv] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `&0 < &d /\ &0 < &dz` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`j:num`; `&z / &dz`] BEAL_NUM_EXP_SERIES) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_LE_LDIV_EQ; REAL_MUL_LZERO;
      REAL_MUL_LID; REAL_OF_NUM_LE; LE_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&sl' / &d <= &sl / &d /\
    (&sl + &f + &2 * (&tl + &e)) / &d <= &su' / &d`
  MP_TAC THENL
   [ASM_SMT_TAC[REAL_LE_DIV2_EQ];
    ALL_TAC] THEN
  ASM_SMT_TAC[]);;
(* ------------------------------------------------------------------------- *)
(* Part 3. Squaring, negative arguments, widening, and the passage from the  *)
(* dyadic points to an interval of arguments.                                *)
(* ------------------------------------------------------------------------- *)

let BEAL_NUM_EXP_ZERO = prove
 (`!d. &1 / &1 <= exp(&0 / &d) /\ exp(&0 / &d) <= &1 / &1`,
  REWRITE_TAC[real_div; REAL_MUL_LZERO; REAL_EXP_0; REAL_MUL_LID;
              REAL_INV_1; REAL_LE_REFL]);;

let BEAL_NUM_EXP_GE_1 = prove
 (`!x a. &0 <= a /\ a <= x ==> &1 <= exp x`,
  ASM_SMT_TAC[REAL_EXP_LE_X]);;

let BEAL_NUM_EXP_LE_1 = prove
 (`!x b. x <= b /\ b <= &0 ==> exp x <= &1`,
  ASM_SMT_TAC[REAL_EXP_0; REAL_EXP_MONO_LE]);;

let BEAL_NUM_EXP_SQUARE = prove
 (`!z dz dz2 d cl cu cl' cu'.
        ~(dz = 0) /\ ~(d = 0) /\ 2 * dz = dz2 /\
        (&cl / &d <= exp(&z / &dz2) /\ exp(&z / &dz2) <= &cu / &d) /\
        cl' * d <= cl * cl /\ cu * cu <= cu' * d
        ==> &cl' / &d <= exp(&z / &dz) /\ exp(&z / &dz) <= &cu' / &d`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (is_var o rand o concl)) THEN
  SUBGOAL_THEN `&0 < &d /\ &0 < &dz` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `exp(&z / &dz) = exp(&z / &(2 * dz)) pow 2` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_EXP_N] THEN AP_TERM_TAC THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN
    UNDISCH_TAC `&0 < &dz` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `(&cl / &d) pow 2` THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[REAL_POW_DIV; REAL_POW_2; REAL_LE_RDIV_EQ; REAL_LT_MUL] THEN
      REWRITE_TAC[real_div; GSYM REAL_MUL_ASSOC] THEN
      ASM_SIMP_TAC[REAL_FIELD `&0 < d ==> inv d * d * d = d`] THEN
      REWRITE_TAC[REAL_OF_NUM_MUL; REAL_OF_NUM_LE] THEN ASM_REWRITE_TAC[];
      ASM_SMT_TAC[REAL_POW_LE2; REAL_LE_DIV]];
    TRANS_TAC REAL_LE_TRANS `(&cu / &d) pow 2` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[REAL_EXP_POS_LE];
      ASM_SIMP_TAC[REAL_POW_DIV; REAL_POW_2; REAL_LE_LDIV_EQ; REAL_LT_MUL] THEN
      REWRITE_TAC[real_div; GSYM REAL_MUL_ASSOC] THEN
      ASM_SIMP_TAC[REAL_FIELD `&0 < d ==> inv d * d * d = d`] THEN
      REWRITE_TAC[REAL_OF_NUM_MUL; REAL_OF_NUM_LE] THEN ASM_REWRITE_TAC[]]]);;

let BEAL_NUM_EXP_NEG_POINT = prove
 (`!g dz d el eu.
        0 < el /\ ~(d = 0) /\
        &el / &d <= exp(&g / &dz) /\ exp(&g / &dz) <= &eu / &d
        ==> &d / &eu <= exp(-- &g / &dz) /\ exp(-- &g / &dz) <= &d / &el`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[REAL_ARITH `-- a / b:real = --(a / b)`; REAL_EXP_NEG] THEN
  SUBGOAL_THEN `&d / &eu = inv(&eu / &d) /\ &d / &el = inv(&el / &d)`
   (CONJUNCTS_THEN SUBST1_TAC)
  THENL [REWRITE_TAC[REAL_INV_DIV]; ALL_TAC] THEN
  CONJ_TAC THEN MATCH_MP_TAC REAL_LE_INV2 THEN
  ASM_REWRITE_TAC[REAL_EXP_POS_LT] THEN
  MATCH_MP_TAC REAL_LT_DIV THEN REWRITE_TAC[REAL_OF_NUM_LT] THEN
  ASM_ARITH_TAC);;

let BEAL_NUM_EXP_WIDEN = prove
 (`!z k zu dz d eu eu'.
        ~(dz = 0) /\ ~(d = 0) /\ k * k <= dz /\ z + k = zu /\
        exp(&z / &dz) <= &eu / &d /\
        eu * (dz + k + 1) <= eu' * dz
        ==> exp(&zu / &dz) <= &eu' / &d`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (is_var o rand o concl)) THEN
  SUBGOAL_THEN `&0 < &d /\ &0 < &dz` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_ADD; real_div; REAL_ADD_RDISTRIB] THEN
  REWRITE_TAC[GSYM real_div; REAL_EXP_ADD] THEN
  TRANS_TAC REAL_LE_TRANS `&eu / &d * (&1 + (&k + &1) / &dz)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_REWRITE_TAC[REAL_EXP_POS_LE] THEN
    SUBGOAL_THEN `&0 <= &k / &dz /\ &k / &dz <= &1 /\
                  (&k / &dz) pow 2 <= &1 / &dz`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_DIV; REAL_POS; REAL_LE_LDIV_EQ; REAL_MUL_LID;
        REAL_OF_NUM_LE] THEN CONJ_TAC THENL
       [ASM_SMT_TAC[LE_SQUARE_REFL];
        ASM_SIMP_TAC[REAL_POW_DIV; REAL_POW_2; REAL_LE_LDIV_EQ;
          REAL_LT_MUL] THEN
        REWRITE_TAC[real_div; GSYM REAL_MUL_ASSOC] THEN
        ASM_SIMP_TAC[REAL_FIELD `&0 < d ==> inv d * d * d = d`] THEN
        REWRITE_TAC[REAL_MUL_LID; REAL_OF_NUM_MUL; REAL_OF_NUM_LE] THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    ASM_SMT_TAC[BEAL_NUM_EXP_QUAD];
    SUBGOAL_THEN
     `&eu / &d * (&1 + (&k + &1) / &dz) =
      ((&eu * (&dz + &k + &1)) / &dz) / &d`
    SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < &d` THEN UNDISCH_TAC `&0 < &dz` THEN
      CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    ASM_SMT_TAC[REAL_LE_DIV2_EQ; REAL_LE_LDIV_EQ; REAL_OF_NUM_MUL;
      REAL_OF_NUM_LE]]);;

let BEAL_NUM_EXP_LOWER_POS = prove
 (`!x a zl dz l. &zl / &dz <= a /\ a <= x /\ l <= exp(&zl / &dz)
                 ==> l <= exp x`,
  ASM_SMT_TAC[REAL_LE_TRANS; REAL_EXP_MONO_LE]);;

let BEAL_NUM_EXP_UPPER_POS = prove
 (`!x b zu dz u. x <= b /\ b <= &zu / &dz /\ exp(&zu / &dz) <= u
                 ==> exp x <= u`,
  ASM_SMT_TAC[REAL_LE_TRANS; REAL_EXP_MONO_LE]);;

let BEAL_NUM_EXP_LOWER_NEG = prove
 (`!x a zu dz d eu.
        -- &zu / &dz <= a /\ a <= x /\ exp(&zu / &dz) <= &eu / &d
        ==> &d / &eu <= exp x`,
  ASM_SMT_TAC[REAL_LE_TRANS; REAL_EXP_NEG; REAL_INV_DIV; REAL_LE_INV2;
    REAL_EXP_POS_LT; REAL_EXP_MONO_LE]);;

let BEAL_NUM_EXP_UPPER_NEG = prove
 (`!x b zl dz d el.
        0 < el /\ ~(d = 0) /\
        x <= b /\ b <= -- &zl / &dz /\ &el / &d <= exp(&zl / &dz)
        ==> exp x <= &d / &el`,
  ASM_SMT_TAC[REAL_LE_TRANS; REAL_EXP_MONO_LE; REAL_EXP_NEG; REAL_INV_DIV;
    REAL_LE_INV2; REAL_LT_DIV]);;

(* ------------------------------------------------------------------------- *)
(* Part 4. The logarithm: x between al/bl and au/bu, 2^e = kn/kd, a guess g  *)
(* = gn/d with exp g between pl/ql and pu/qu, and log(kn/kd) between cn/d    *)
(* and cn'/d; dl and du absorb what is left.                                 *)
(* ------------------------------------------------------------------------- *)

let BEAL_NUM_LOG_REAL = prove
 (`!x l u k el eu dl du g c c'.
        &0 < l /\ l <= x /\ x <= u /\ &0 < k /\
        el <= exp g /\ exp g <= eu /\
        c <= log k /\ log k <= c' /\
        &0 <= dl /\ &0 <= du /\
        k * eu <= l * (&1 + dl) /\ u <= k * el * (&1 + du)
        ==> c + g - dl <= log x /\ log x <= c' + g + du`,
  REPEAT STRIP_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `log l` THEN CONJ_TAC THENL
     [ALL_TAC; MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REWRITE_TAC[]] THEN
    SUBGOAL_THEN `log(k * exp g) <= log(l * (&1 + dl))` MP_TAC THENL
     [MATCH_MP_TAC LOG_MONO_LE_IMP THEN
      ASM_SIMP_TAC[REAL_LT_MUL; REAL_EXP_POS_LT] THEN
      TRANS_TAC REAL_LE_TRANS `(k:real) * eu` THEN ASM_SMT_TAC[REAL_LE_LMUL];
      ALL_TAC] THEN
    ASM_SMT_TAC[LOG_MUL; REAL_EXP_POS_LT; LOG_EXP; LOG_LE];
    SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `log u` THEN CONJ_TAC THENL
     [MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `log u <= log(k * exp g * (&1 + du))` MP_TAC THENL
     [ASM_SMT_TAC[LOG_MONO_LE_IMP; REAL_LE_TRANS; REAL_LE_RMUL];
      ALL_TAC] THEN
    ASM_SMT_TAC[LOG_MUL; REAL_EXP_POS_LT; LOG_EXP; REAL_LT_MUL; LOG_LE]]);;

let BEAL_NUM_LOG_LEMMA = prove
 (`!x al bl au bu kn kd pl ql pu qu d dl du (gn:real) (cn:real) (cn':real).
        (0 < al /\ 0 < bl /\ 0 < bu /\ 0 < kn /\ 0 < kd /\
         0 < ql /\ 0 < qu /\ 0 < d) /\
        (&al / &bl <= x /\ x <= &au / &bu) /\
        (&pl / &ql <= exp(gn / &d) /\ exp(gn / &d) <= &pu / &qu) /\
        (cn / &d <= log(&kn / &kd) /\ log(&kn / &kd) <= cn' / &d) /\
        kn * pu * bl * d <= al * (d + dl) * kd * qu /\
        au * kd * ql * d <= kn * pl * (d + du) * bu
        ==> (cn + gn - &dl) / &d <= log x /\
            log x <= (cn' + gn + &du) / &d`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `&0 < &al /\ &0 < &bl /\ &0 < &bu /\ &0 < &kn /\ &0 < &kd /\
    &0 < &ql /\ &0 < &qu /\ &0 < &d`
  STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[REAL_OF_NUM_LT]; ALL_TAC] THEN
  MP_TAC(SPECL
   [`x:real`; `&al / &bl`; `&au / &bu`; `&kn / &kd`; `&pl / &ql`;
    `&pu / &qu`; `&dl / &d`; `&du / &d`; `(gn:real) / &d`;
    `(cn:real) / &d`; `(cn':real) / &d`] BEAL_NUM_LOG_REAL) THEN
  ASM_SIMP_TAC[REAL_LT_DIV; REAL_LE_DIV; REAL_POS] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [SUBGOAL_THEN
       `&kn / &kd * &pu / &qu = (&kn * &pu) / (&kd * &qu) /\
        &al / &bl * (&1 + &dl / &d) = (&al * (&d + &dl)) / (&bl * &d)`
       (CONJUNCTS_THEN SUBST1_TAC)
      THENL
       [MAP_EVERY UNDISCH_TAC
         [`&0 < &kd`; `&0 < &qu`; `&0 < &bl`; `&0 < &d`] THEN
        CONV_TAC REAL_FIELD;
        ALL_TAC] THEN
      ASM_SIMP_TAC[RAT_LEMMA4; REAL_LT_MUL; REAL_OF_NUM_ADD; REAL_OF_NUM_MUL;
        REAL_OF_NUM_LE] THEN
      UNDISCH_TAC `kn * pu * bl * d <= al * (d + dl) * kd * qu` THEN
      REWRITE_TAC[MULT_AC];
      SUBGOAL_THEN
       `&kn / &kd * &pl / &ql * (&1 + &du / &d) =
        (&kn * &pl * (&d + &du)) / (&kd * &ql * &d)`
      SUBST1_TAC THENL
       [MAP_EVERY UNDISCH_TAC [`&0 < &kd`; `&0 < &ql`; `&0 < &d`] THEN
        CONV_TAC REAL_FIELD;
        ALL_TAC] THEN
      ASM_SMT_TAC[RAT_LEMMA4; REAL_LT_MUL; REAL_OF_NUM_ADD; REAL_OF_NUM_MUL;
        REAL_OF_NUM_LE]];
    ASM_SIMP_TAC[real_div; REAL_ADD_RDISTRIB; REAL_SUB_RDISTRIB]]);;

let BEAL_NUM_LOG_SPLIT = prove
 (`!x l u a b.
        &0 < l /\ (l <= x /\ x <= u) /\ a <= log l /\ log u <= b
        ==> a <= log x /\ log x <= b`,
  ASM_SMT_TAC[LOG_MONO_LE_IMP]);;

let BEAL_NUM_LOG_POW2_ZERO = prove
 (`!d. &0 / &d <= log(&1 / &1) /\ log(&1 / &1) <= &0 / &d`,
  REWRITE_TAC[REAL_DIV_1; LOG_1; real_div; REAL_MUL_LZERO; REAL_LE_REFL]);;

let BEAL_NUM_LOG_POW2_POS = prove
 (`!e k d a b ea eb.
        (&a / &d <= log(&2) /\ log(&2) <= &b / &d) /\
        2 EXP e = k /\ e * a = ea /\ e * b = eb
        ==> &ea / &d <= log(&k / &1) /\ log(&k / &1) <= &eb / &d`,
  ASM_SMT_TAC[REAL_OF_NUM_POW; LOG_POW; REAL_OF_NUM_MUL; real_div;
    REAL_MUL_ASSOC; REAL_LE_LMUL]);;

let BEAL_NUM_LOG_POW2_NEG = prove
 (`!e k d a b ea eb.
        (&a / &d <= log(&2) /\ log(&2) <= &b / &d) /\
        2 EXP e = k /\ e * a = ea /\ e * b = eb
        ==> -- &eb / &d <= log(&1 / &k) /\ log(&1 / &k) <= -- &ea / &d`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_NUM_LOG_POW2_POS) THEN
  ASM_SMT_TAC[EXP_LT_0; LOG_DIV]);;
(* ------------------------------------------------------------------------- *)
(* Part 5. Interval rules for the arithmetic operations.                     *)
(* ------------------------------------------------------------------------- *)

let BEAL_NUM_IV_PT = prove
 (`!(x:real) c. x = c ==> c <= x /\ x <= c`,
  SIMP_TAC[REAL_LE_REFL]);;

let BEAL_NUM_IV_EQ = prove
 (`!(x:real) y l u. x = y /\ l <= y /\ y <= u ==> l <= x /\ x <= u`,
  SIMP_TAC[]);;

let BEAL_NUM_IV_ROUND = prove
 (`!(x:real) l u l' u'. l' <= l /\ u <= u' /\ l <= x /\ x <= u
                        ==> l' <= x /\ x <= u'`,
  REAL_ARITH_TAC);;

let BEAL_NUM_SIGN_FRAC_POS = prove
 (`!a b. &0 <= &a / &b`,
  SIMP_TAC[REAL_LE_DIV; REAL_POS]);;

let BEAL_NUM_SIGN_INT_NEG = prove
 (`!a. -- &a <= &0`,
  REWRITE_TAC[REAL_ARITH `--x <= &0 <=> &0 <= x`; REAL_POS]);;

let BEAL_NUM_SIGN_FRAC_NEG = prove
 (`!a b. -- &a / &b <= &0`,
  SIMP_TAC[REAL_ARITH `--x / y <= &0 <=> &0 <= x / y`; REAL_LE_DIV;
    REAL_POS]);;

let BEAL_NUM_IV_NEG = prove
 (`!x l u. l <= x /\ x <= u ==> --u <= --x /\ --x <= --l`,
  REAL_ARITH_TAC);;

let BEAL_NUM_IV_ADD = prove
 (`!(x:real) y l1 u1 l2 u2.
        (l1 <= x /\ x <= u1) /\ (l2 <= y /\ y <= u2)
        ==> l1 + l2 <= x + y /\ x + y <= u1 + u2`,
  REAL_ARITH_TAC);;

let BEAL_NUM_IV_SUB = prove
 (`!(x:real) y l1 u1 l2 u2.
        (l1 <= x /\ x <= u1) /\ (l2 <= y /\ y <= u2)
        ==> l1 - u2 <= x - y /\ x - y <= u1 - l2`,
  REAL_ARITH_TAC);;

let BEAL_NUM_IV_MAX = prove
 (`!x y l1 u1 l2 u2.
        (l1 <= x /\ x <= u1) /\ (l2 <= y /\ y <= u2)
        ==> max l1 l2 <= max x y /\ max x y <= max u1 u2`,
  REAL_ARITH_TAC);;

let BEAL_NUM_IV_MIN = prove
 (`!x y l1 u1 l2 u2.
        (l1 <= x /\ x <= u1) /\ (l2 <= y /\ y <= u2)
        ==> min l1 l2 <= min x y /\ min x y <= min u1 u2`,
  REAL_ARITH_TAC);;

let BEAL_NUM_IV_ABS_POS = prove
 (`!x l u. &0 <= l /\ l <= x /\ x <= u ==> l <= abs x /\ abs x <= u`,
  REAL_ARITH_TAC);;

let BEAL_NUM_IV_ABS_NEG = prove
 (`!x l u. u <= &0 /\ l <= x /\ x <= u ==> --u <= abs x /\ abs x <= --l`,
  REAL_ARITH_TAC);;

let BEAL_NUM_IV_ABS_MIX = prove
 (`!x l u m. (--m <= l /\ u <= m) /\ l <= x /\ x <= u
             ==> &0 <= abs x /\ abs x <= m`,
  REAL_ARITH_TAC);;

(* Multiplication: the nine sign patterns (P: 0 <= l; N: u <= 0; M: other). *)

let BEAL_NUM_IV_MUL_TAC (prods:(term*term) list) =
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MAP_EVERY (fun (a,b) ->
    MP_TAC(ISPECL [a;b] REAL_LE_MUL) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC]) prods THEN
  ASM_REAL_ARITH_TAC;;

let BEAL_NUM_IV_MUL_PP = prove
 (`!x y l1 u1 l2 u2.
        (&0 <= l1 /\ &0 <= l2) /\ (l1 <= x /\ x <= u1) /\ (l2 <= y /\ y <= u2)
        ==> l1 * l2 <= x * y /\ x * y <= u1 * u2`,
  BEAL_NUM_IV_MUL_TAC
   [`x - l1:real`,`y:real`; `l1:real`,`y - l2:real`;
    `u1 - x:real`,`u2:real`; `x:real`,`u2 - y:real`]);;

let BEAL_NUM_IV_MUL_PN = prove
 (`!x y l1 u1 l2 u2.
        (&0 <= l1 /\ u2 <= &0) /\ (l1 <= x /\ x <= u1) /\ (l2 <= y /\ y <= u2)
        ==> u1 * l2 <= x * y /\ x * y <= l1 * u2`,
  BEAL_NUM_IV_MUL_TAC
   [`u1 - x:real`,`--l2:real`; `x:real`,`y - l2:real`;
    `x - l1:real`,`--u2:real`; `x:real`,`u2 - y:real`]);;

let BEAL_NUM_IV_MUL_PM = prove
 (`!x y l1 u1 l2 u2.
        (&0 <= l1 /\ l2 <= &0 /\ &0 <= u2) /\
        (l1 <= x /\ x <= u1) /\ (l2 <= y /\ y <= u2)
        ==> u1 * l2 <= x * y /\ x * y <= u1 * u2`,
  BEAL_NUM_IV_MUL_TAC
   [`u1 - x:real`,`--l2:real`; `x:real`,`y - l2:real`;
    `u1 - x:real`,`u2:real`; `x:real`,`u2 - y:real`]);;

let BEAL_NUM_IV_MUL_NP = prove
 (`!x y l1 u1 l2 u2.
        (u1 <= &0 /\ &0 <= l2) /\ (l1 <= x /\ x <= u1) /\ (l2 <= y /\ y <= u2)
        ==> l1 * u2 <= x * y /\ x * y <= u1 * l2`,
  BEAL_NUM_IV_MUL_TAC
   [`x - l1:real`,`u2:real`; `--x:real`,`u2 - y:real`;
    `u1 - x:real`,`l2:real`; `--x:real`,`y - l2:real`]);;

let BEAL_NUM_IV_MUL_NN = prove
 (`!x y l1 u1 l2 u2.
        (u1 <= &0 /\ u2 <= &0) /\ (l1 <= x /\ x <= u1) /\ (l2 <= y /\ y <= u2)
        ==> u1 * u2 <= x * y /\ x * y <= l1 * l2`,
  BEAL_NUM_IV_MUL_TAC
   [`u1 - x:real`,`--u2:real`; `--x:real`,`u2 - y:real`;
    `x - l1:real`,`--l2:real`; `--x:real`,`y - l2:real`]);;

let BEAL_NUM_IV_MUL_NM = prove
 (`!x y l1 u1 l2 u2.
        (u1 <= &0 /\ l2 <= &0 /\ &0 <= u2) /\
        (l1 <= x /\ x <= u1) /\ (l2 <= y /\ y <= u2)
        ==> l1 * u2 <= x * y /\ x * y <= l1 * l2`,
  BEAL_NUM_IV_MUL_TAC
   [`x - l1:real`,`u2:real`; `--x:real`,`u2 - y:real`;
    `x - l1:real`,`--l2:real`; `--x:real`,`y - l2:real`]);;

let BEAL_NUM_IV_MUL_MP = prove
 (`!x y l1 u1 l2 u2.
        (l1 <= &0 /\ &0 <= u1 /\ &0 <= l2) /\
        (l1 <= x /\ x <= u1) /\ (l2 <= y /\ y <= u2)
        ==> l1 * u2 <= x * y /\ x * y <= u1 * u2`,
  BEAL_NUM_IV_MUL_TAC
   [`x - l1:real`,`y:real`; `--l1:real`,`u2 - y:real`;
    `u1 - x:real`,`y:real`; `u1:real`,`u2 - y:real`]);;

let BEAL_NUM_IV_MUL_MN = prove
 (`!x y l1 u1 l2 u2.
        (l1 <= &0 /\ &0 <= u1 /\ u2 <= &0) /\
        (l1 <= x /\ x <= u1) /\ (l2 <= y /\ y <= u2)
        ==> u1 * l2 <= x * y /\ x * y <= l1 * l2`,
  BEAL_NUM_IV_MUL_TAC
   [`u1 - x:real`,`--y:real`; `u1:real`,`y - l2:real`;
    `x - l1:real`,`--y:real`; `--l1:real`,`y - l2:real`]);;

let BEAL_NUM_IV_MUL_MM = prove
 (`!x y l1 u1 l2 u2.
        (l1 <= &0 /\ &0 <= u1 /\ l2 <= &0 /\ &0 <= u2) /\
        (l1 <= x /\ x <= u1) /\ (l2 <= y /\ y <= u2)
        ==> min (l1 * u2) (u1 * l2) <= x * y /\
            x * y <= max (l1 * l2) (u1 * u2)`,
  REPEAT GEN_TAC THEN
  DISJ_CASES_TAC(REAL_ARITH `&0 <= x \/ x <= &0`) THEN
  DISJ_CASES_TAC(REAL_ARITH `&0 <= y \/ y <= &0`) THENL
   (map BEAL_NUM_IV_MUL_TAC
     [[`x:real`,`y:real`; `--l1:real`,`u2:real`;
       `u1 - x:real`,`u2:real`; `x:real`,`u2 - y:real`];
      [`x:real`,`--y:real`; `u1:real`,`u2:real`;
       `u1 - x:real`,`--l2:real`; `x:real`,`y - l2:real`];
      [`--x:real`,`y:real`; `u1:real`,`u2:real`;
       `x - l1:real`,`u2:real`; `--x:real`,`u2 - y:real`];
      [`--x:real`,`--y:real`; `--l1:real`,`u2:real`;
       `x - l1:real`,`--l2:real`; `--x:real`,`y - l2:real`]]));;

let BEAL_NUM_IV_INV_POS = prove
 (`!x l u. &0 < l /\ l <= x /\ x <= u ==> inv u <= inv x /\ inv x <= inv l`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC);;

let BEAL_NUM_IV_INV_NEG = prove
 (`!x l u. u < &0 /\ l <= x /\ x <= u ==> inv u <= inv x /\ inv x <= inv l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`--x:real`; `--u:real`; `--l:real`] BEAL_NUM_IV_INV_POS) THEN
  REWRITE_TAC[REAL_INV_NEG] THEN ASM_REAL_ARITH_TAC);;

let BEAL_NUM_IV_DIV = prove
 (`!x y l u. l <= x * inv y /\ x * inv y <= u ==> l <= x / y /\ x / y <= u`,
  REWRITE_TAC[real_div]);;

(* Powers with a natural exponent. *)

let BEAL_NUM_IV_POW_POS = prove
 (`!n x l u. &0 <= l /\ l <= x /\ x <= u
             ==> l pow n <= x pow n /\ x pow n <= u pow n`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC);;

let BEAL_NUM_IV_POW_ODD = prove
 (`!n x l u. ODD n /\ l <= x /\ x <= u
             ==> l pow n <= x pow n /\ x pow n <= u pow n`,
  ASM_SIMP_TAC[REAL_POW_LE2_ODD]);;

let BEAL_NUM_IV_POW_NEG_EVEN = prove
 (`!n x l u. EVEN n /\ u <= &0 /\ l <= x /\ x <= u
             ==> u pow n <= x pow n /\ x pow n <= l pow n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `--x:real`; `--u:real`; `--l:real`]
    BEAL_NUM_IV_POW_POS) THEN
  ASM_SMT_TAC[REAL_POW_NEG]);;

let BEAL_NUM_IV_POW_MIX_EVEN = prove
 (`!n x l u m. EVEN n /\ (--m <= l /\ u <= m) /\ l <= x /\ x <= u
               ==> &0 <= x pow n /\ x pow n <= m pow n`,
  ASM_SMT_TAC[real_abs; REAL_POW_NEG; REAL_POW_LE; REAL_POW_LE2]);;

(* Large powers of an enclosure go by repeated squaring. *)

let BEAL_NUM_POW_EVEN = prove
 (`!x m n. m + m = n ==> x pow n = x pow m * x pow m`,
  ASM_SMT_TAC[REAL_POW_ADD]);;

let BEAL_NUM_POW_ODD = prove
 (`!x m n. SUC(m + m) = n ==> x pow n = x * (x pow m * x pow m)`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[real_pow; REAL_POW_ADD]);;

let BEAL_NUM_POW_EVEN_POS = prove
 (`!x m n. m + m = n ==> &0 <= x pow n`,
  ASM_SMT_TAC[REAL_POW_ADD; REAL_LE_SQUARE]);;

(* Square roots and n-th roots from powers of the bounds. *)

let BEAL_NUM_IV_SQRT_LO_POS = prove
 (`!x l c. c pow 2 <= l /\ l <= x ==> c <= sqrt x`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_RSQRT THEN ASM_REAL_ARITH_TAC);;

let BEAL_NUM_IV_SQRT_HI_POS = prove
 (`!x u h. &0 <= h /\ u <= h pow 2 /\ x <= u ==> sqrt x <= h`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_LSQRT THEN ASM_REAL_ARITH_TAC);;

let BEAL_NUM_IV_SQRT_LO_NEG = prove
 (`!x l h. &0 <= h /\ --l <= h pow 2 /\ l <= x ==> --h <= sqrt x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`--x:real`; `--l:real`; `h:real`] BEAL_NUM_IV_SQRT_HI_POS) THEN
  REWRITE_TAC[SQRT_NEG] THEN ASM_REAL_ARITH_TAC);;

let BEAL_NUM_IV_SQRT_HI_NEG = prove
 (`!x u c. c pow 2 <= --u /\ x <= u ==> sqrt x <= --c`,
  ASM_SMT_TAC[BEAL_NUM_IV_SQRT_LO_POS; SQRT_NEG]);;

let BEAL_NUM_IV_ROOT_LO_POS = prove
 (`!n x l c. ~(n = 0) /\ &0 <= c /\ c pow n <= l /\ l <= x
             ==> c <= root n x`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[REAL_LE_ROOT] THEN ASM_REAL_ARITH_TAC);;

let BEAL_NUM_IV_ROOT_HI_POS = prove
 (`!n x u h. ~(n = 0) /\ &0 <= h /\ u <= h pow n /\ x <= u
             ==> root n x <= h`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[REAL_ROOT_LE] THEN ASM_REAL_ARITH_TAC);;

let BEAL_NUM_IV_ROOT_LO_NEG = prove
 (`!n x l h. ~(n = 0) /\ &0 <= h /\ --l <= h pow n /\ l <= x
             ==> --h <= root n x`,
  ASM_SMT_TAC[BEAL_NUM_IV_ROOT_HI_POS; ROOT_NEG; REAL_LE_NEG2]);;

let BEAL_NUM_IV_ROOT_HI_NEG = prove
 (`!n x u c. ~(n = 0) /\ &0 <= c /\ c pow n <= --u /\ x <= u
             ==> root n x <= --c`,
  ASM_SMT_TAC[BEAL_NUM_IV_ROOT_LO_POS; ROOT_NEG; REAL_LE_NEG2]);;

(* Real powers of a positive base. *)

let BEAL_NUM_IV_RPOW = prove
 (`!x y l a b.
        &0 < l /\ l <= x /\ a <= exp(y * log x) /\ exp(y * log x) <= b
        ==> a <= x rpow y /\ x rpow y <= b`,
  ASM_SMT_TAC[rpow]);;

let BEAL_NUM_IV_ANTISYM = prove
 (`!(x:real) c. c <= x /\ x <= c ==> x = c`,
  REAL_ARITH_TAC);;

let BEAL_NUM_IV_ROOT_EXP = prove
 (`!n x l a b.
        ~(n = 0) /\ &0 < l /\ l <= x /\
        a <= exp(log x / &n) /\ exp(log x / &n) <= b
        ==> a <= root n x /\ root n x <= b`,
  ASM_SMT_TAC[ROOT_EXP_LOG]);;

(* The comparisons at the end. *)

let BEAL_NUM_CMP_LE = prove
 (`!(s:real) t us lt. s <= us /\ us <= lt /\ lt <= t ==> s <= t`,
  REAL_ARITH_TAC);;

let BEAL_NUM_CMP_LT = prove
 (`!(s:real) t us lt. s <= us /\ us < lt /\ lt <= t ==> s < t`,
  REAL_ARITH_TAC);;
