(* ========================================================================= *)
(* Concentration of the positive-slot degrees. On positive-slot monomials in *)
(* two independent Witt vectors, tilt exponentially by the energy as in      *)
(* ABC/abc_count_tilt.ml: the mean X-weight is about R times the harmonic    *)
(* sum, with second moment about it bounded by 3 R^2 times the sum of the    *)
(* inverse squares, even on a large finite box. Choosing R, the mean is set  *)
(* just below D/2 with small fluctuations, and the output is a single linear *)
(* inequality between the moments on an energy sublevel grid                 *)
(* (abc_count_budget, ABC_COUNT_EXISTS_BUDGET).                              *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Encodings of ABC/abc_count_statement.ml and ABC/abc_count_tilt.ml.      *)
(*   The slots are abc_count_slot s (ABC/abc_count_statement.ml); the        *)
(*   finitely supported exponents on the slots are the set abc_count_exps s  *)
(*   of the m:num#num->num with monomial_vars m in the slots. The weight of  *)
(*   a monomial is abc_witt_weight, for the weights abc_witt_wt p,           *)
(*   abc_witt_energy p (the energy) and abc_count_x_wt p (the X-weight).     *)
(* - The box is abc_count_box s D: s times D at the positive slots, 0 at the *)
(*   base slots and outside the slots (ABC_COUNT_BOX_APPLY on the slots).    *)
(*   The grid is the set abc_count_grid p s D L of the m below the box       *)
(*   (monomial_divides m (abc_count_box s D)) with energy at most L.         *)
(* - The moment budget is the predicate abc_count_budget p s D eps KK L M,   *)
(*   a conjunction of five conditions. The logarithm of s is log(&s)         *)
(*   (2 <= s is a hypothesis).                                               *)
(* - The lemmas ABC_COUNT_CONC_... (positive slots, harmonic sums and        *)
(*   moments; ABC_COUNT_CONC_OF_TEMPERATURE: from a temperature to a budget) *)
(*   are auxiliary.                                                          *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_count_statement.ml";;
needs "ABC/abc_count_tilt.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Exponents on the slots, the box and the grid.                             *)
(* ------------------------------------------------------------------------- *)

let abc_count_exps = new_definition
 `abc_count_exps (s:num) =
        {m:num#num->num | monomial_vars m SUBSET abc_count_slot s}`;;

let abc_count_box = new_definition
 `abc_count_box (s:num) (D:num) =
        \v:num#num. if v IN abc_count_slot s /\ ~(SND v = 0) then s * D
                    else 0`;;

let abc_count_grid = new_definition
 `abc_count_grid (p:num) (s:num) (D:num) (L:real) =
        {m:num#num->num | monomial_divides m (abc_count_box s D) /\
                          abc_witt_weight (abc_witt_energy p) m <= L}`;;

let ABC_COUNT_BOX_APPLY = prove
 (`!s D (i:num#num).
        i IN abc_count_slot s
        ==> abc_count_box s D i = if SND i = 0 then 0 else s * D`,
  ASM_SMT_TAC[abc_count_box]);;

(* ------------------------------------------------------------------------- *)
(* The moment budget.                                                        *)
(* ------------------------------------------------------------------------- *)

let abc_count_budget = new_definition
 `abc_count_budget (p:num) (s:num) (D:num) (eps:real) (KK:real) (L:real)
                   (M:real) <=>
        &100 <= eps * &D /\
        L <= &s * &D /\
        (&1 / &2 - eps / &8) * &D <= M /\
        M <= &D / &2 /\
        &0 < sum (abc_count_grid p s D L)
               (\x. eps * &D * (&D - abc_witt_weight (abc_witt_wt p) x) -
                    KK * (&16 * (abc_witt_weight (abc_count_x_wt p) x - M)
                                pow 2))`;;

(* ------------------------------------------------------------------------- *)
(* Positive slots, harmonic sums and moments (auxiliary lemmas).             *)
(* ------------------------------------------------------------------------- *)

let ABC_COUNT_CONC_BOTH = prove
 (`!s. {v:num#num | FST v < 2 /\ 0 < SND v /\ SND v < s} =
       IMAGE (\j. (0,j)) (1..s-1) UNION IMAGE (\j. (1,j)) (1..s-1)`,
  REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_THM; IN_UNION; IN_IMAGE;
              PAIR_EQ; IN_NUMSEG] THEN
  ASM_SMT_TAC[]);;

let ABC_COUNT_CONC_BOTH_FINITE = prove
 (`!s. FINITE {v:num#num | FST v < 2 /\ 0 < SND v /\ SND v < s}`,
  SIMP_TAC[ABC_COUNT_CONC_BOTH; FINITE_UNION; FINITE_IMAGE; FINITE_NUMSEG]);;

let ABC_COUNT_CONC_SUM_BOTH = prove
 (`!s (f:num#num->real).
        sum {v:num#num | FST v < 2 /\ 0 < SND v /\ SND v < s} f =
        sum(1..s-1) (\j. f(0,j)) + sum(1..s-1) (\j. f(1,j))`,
  ASM_SMT_TAC[ABC_COUNT_CONC_BOTH; SUM_UNION; FINITE_IMAGE; FINITE_NUMSEG;
    DISJOINT; IN_IMAGE; SUM_IMAGE; o_DEF]);;

let ABC_COUNT_CONC_LOG_LE_H = prove
 (`!s. 2 <= s ==> log(&s) <= sum(1..s-1) (\j. inv(&j))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`1`; `s - 1`]
    (INST [`\j. log(&j)`,`f:num->real`] SUM_DIFFS_ALT)) THEN
  ASM_SIMP_TAC[ARITH_RULE `2 <= s ==> 1 <= s - 1 /\ s - 1 + 1 = s`;
               LOG_1; REAL_SUB_RZERO] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC SUM_LE_NUMSEG THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 < &j` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `inv(&j)` LOG_LE) THEN
  ANTS_TAC THENL [SIMP_TAC[REAL_LE_INV; REAL_POS]; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `a = b ==> b <= c ==> a <= c`) THEN
  SUBGOAL_THEN `&1 + inv(&j) = &(j + 1) / &j` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN UNDISCH_TAC `&0 < &j` THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC LOG_DIV THEN
  ASM_REWRITE_TAC[REAL_OF_NUM_LT] THEN ARITH_TAC);;

let ABC_COUNT_CONC_CENTER_X = prove
 (`!p s R.
        abc_count_tilt_center
          {v:num#num | FST v < 2 /\ 0 < SND v /\ SND v < s}
          (abc_witt_energy p) (abc_count_x_wt p) R =
        sum(1..s-1) (\j. abc_count_tilt_mu R (&j * &p pow j) * &p pow j)`,
  REWRITE_TAC[abc_count_tilt_center; ABC_COUNT_CONC_SUM_BOTH; abc_count_x_wt;
    abc_witt_energy; abc_witt_wt; ARITH_RULE `~((1:num) = 0)`; REAL_MUL_RZERO;
    SUM_0; REAL_ADD_RID]);;

let ABC_COUNT_CONC_CENTER_TWICE = prove
 (`!p s R.
        abc_count_tilt_center
          {v:num#num | FST v < 2 /\ 0 < SND v /\ SND v < s}
          (abc_witt_energy p) (abc_witt_wt p) R =
        &2 * abc_count_tilt_center
               {v:num#num | FST v < 2 /\ 0 < SND v /\ SND v < s}
               (abc_witt_energy p) (abc_count_x_wt p) R`,
  REWRITE_TAC[ABC_COUNT_CONC_CENTER_X; abc_count_tilt_center;
    ABC_COUNT_CONC_SUM_BOTH; abc_witt_energy; abc_witt_wt] THEN
  REAL_ARITH_TAC);;

let ABC_COUNT_CONC_SLOT_POS = prove
 (`!p j. 0 < p /\ 1 <= j ==> &0 < &p pow j /\ &0 < &j`,
  ASM_SMT_TAC[REAL_POW_LT]);;

let ABC_COUNT_CONC_CENTER_UPPER = prove
 (`!p s R.
        0 < p /\ &0 < R
        ==> abc_count_tilt_center
              {v:num#num | FST v < 2 /\ 0 < SND v /\ SND v < s}
              (abc_witt_energy p) (abc_count_x_wt p) R
            <= R * sum(1..s-1) (\j. inv(&j))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ABC_COUNT_CONC_CENTER_X; GSYM SUM_LMUL] THEN
  MATCH_MP_TAC SUM_LE_NUMSEG THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL ABC_COUNT_CONC_SLOT_POS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `R / (&j * &p pow j) * &p pow j` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC ABC_COUNT_TILT_MU_LE THEN ASM_SIMP_TAC[REAL_LT_MUL];
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN
    UNDISCH_TAC `&0 < &p pow j` THEN UNDISCH_TAC `&0 < &j` THEN
    CONV_TAC REAL_FIELD]);;

let ABC_COUNT_CONC_CENTER_LOWER = prove
 (`!p s R.
        0 < p /\ &0 < R
        ==> R * sum(1..s-1) (\j. inv(&j)) <=
            abc_count_tilt_center
              {v:num#num | FST v < 2 /\ 0 < SND v /\ SND v < s}
              (abc_witt_energy p) (abc_count_x_wt p) R +
            &s * &p pow (s - 1)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ABC_COUNT_CONC_CENTER_X; GSYM SUM_LMUL] THEN
  TRANS_TAC REAL_LE_TRANS
   `sum(1..s-1) (\j. abc_count_tilt_mu R (&j * &p pow j) * &p pow j +
                     &p pow (s - 1))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE_NUMSEG THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL ABC_COUNT_CONC_SLOT_POS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    TRANS_TAC REAL_LE_TRANS
     `(abc_count_tilt_mu R (&j * &p pow j) + &1) * &p pow j` THEN
    CONJ_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `R / (&j * &p pow j) * &p pow j` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_EQ_IMP_LE THEN
        UNDISCH_TAC `&0 < &p pow j` THEN UNDISCH_TAC `&0 < &j` THEN
        CONV_TAC REAL_FIELD;
        MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
        MATCH_MP_TAC ABC_COUNT_TILT_LE_MU THEN ASM_SIMP_TAC[REAL_LT_MUL]];
      ASM_SMT_TAC[REAL_POW_MONO]];
    REWRITE_TAC[SUM_ADD_NUMSEG; SUM_CONST_NUMSEG] THEN
    MATCH_MP_TAC(REAL_ARITH `b <= c ==> a + b <= a + c`) THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN
    SIMP_TAC[REAL_POW_LE; REAL_POS; REAL_OF_NUM_LE] THEN ARITH_TAC]);;

let ABC_COUNT_CONC_VARIANCE_UPPER = prove
 (`!p s R.
        0 < p /\ &0 < R
        ==> abc_count_tilt_variance_proxy
              {v:num#num | FST v < 2 /\ 0 < SND v /\ SND v < s}
              (abc_witt_energy p) (abc_count_x_wt p) R <= &6 * R pow 2`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[abc_count_tilt_variance_proxy; ABC_COUNT_CONC_SUM_BOTH;
    abc_count_x_wt; abc_witt_energy; abc_witt_wt; ARITH_RULE `~((1:num) = 0)`;
    REAL_ARITH `(&0:real) pow 2 = &0`; REAL_MUL_RZERO; SUM_0;
    REAL_ADD_RID] THEN
  TRANS_TAC REAL_LE_TRANS
   `sum(1..s-1) (\j. &3 * R pow 2 * inv(&j pow 2))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE_NUMSEG THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL ABC_COUNT_CONC_SLOT_POS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    TRANS_TAC REAL_LE_TRANS
     `&3 * (R / (&j * &p pow j)) pow 2 * (&p pow j) pow 2` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[REAL_MUL_ASSOC; REAL_LE_RMUL; REAL_POW_LE; REAL_LT_IMP_LE;
       REAL_POW_2; REAL_LE_SQUARE; ABC_COUNT_TILT_MU_VAR_LE; REAL_LT_MUL];
      MATCH_MP_TAC REAL_EQ_IMP_LE THEN
      UNDISCH_TAC `&0 < &p pow j` THEN UNDISCH_TAC `&0 < &j` THEN
      CONV_TAC REAL_FIELD];
    REWRITE_TAC[SUM_LMUL] THEN
    MP_TAC(SPEC `s - 1` SUM_INV_SQUARE_LE_2) THEN
    MP_TAC(SPEC `R:real` REAL_LE_SQUARE) THEN
    SPEC_TAC(`sum(1..s-1) (\j. inv(&j pow 2))`,`q:real`) THEN
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= r * (&2 - q) ==> &3 * r * q <= &6 * r`) THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC]);;

let ABC_COUNT_CONC_WEIGHT_ENERGY_LE = prove
 (`!p s (x:num#num->num).
        FINITE(monomial_vars x) /\ monomial_vars x SUBSET abc_count_slot s
        ==> abc_witt_weight (abc_witt_energy p) x <=
            &s * abc_witt_weight (abc_witt_wt p) x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_witt_weight; GSYM SUM_LMUL] THEN
  MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `v:num#num` THEN DISCH_TAC THEN REWRITE_TAC[abc_witt_energy] THEN
  SUBGOAL_THEN `&(SND(v:num#num)) <= &s` ASSUME_TAC THENL
   [UNDISCH_TAC `monomial_vars x SUBSET abc_count_slot s` THEN
    REWRITE_TAC[SUBSET; abc_count_slot; IN_ELIM_THM] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH
   `&0 <= (c * w) * (s - b) ==> c * (b * w) <= s * (c * w)`) THEN
  ASM_SIMP_TAC[REAL_LE_MUL; REAL_POS; REAL_SUB_LE; abc_witt_wt; REAL_POW_LE]);;

let ABC_COUNT_CONC_SUPPORT_BOX = prove
 (`!s D. monomial_vars (abc_count_box s D) SUBSET
         {v:num#num | FST v < 2 /\ 0 < SND v /\ SND v < s}`,
  REWRITE_TAC[monomial_vars; abc_count_box; abc_count_slot; SUBSET;
              IN_ELIM_THM] THEN
  ASM_SMT_TAC[]);;

let ABC_COUNT_CONC_ENERGY_POS = prove
 (`!p s (i:num#num).
        0 < p /\ i IN {v:num#num | FST v < 2 /\ 0 < SND v /\ SND v < s}
        ==> &0 < abc_witt_energy p i`,
  ASM_SMT_TAC[abc_witt_energy; abc_witt_wt; REAL_LT_MUL;
    REAL_POW_LT]);;

(* ------------------------------------------------------------------------- *)
(* From a temperature to a budget (internal lemma).                          *)
(* ------------------------------------------------------------------------- *)

let ABC_COUNT_CONC_OF_TEMPERATURE = prove
 (`!p s D eps KK R M V.
        0 < p /\ 2 <= s /\ &0 < R /\ &0 < eps /\ &0 <= KK /\
        &100 <= eps * &D /\
        abc_count_tilt_center
          {v:num#num | FST v < 2 /\ 0 < SND v /\ SND v < s}
          (abc_witt_energy p) (abc_count_x_wt p) R = M /\
        abc_count_tilt_variance_proxy
          {v:num#num | FST v < 2 /\ 0 < SND v /\ SND v < s}
          (abc_witt_energy p) (abc_count_x_wt p) R = V /\
        (&1 / &2 - eps / &8) * &D <= M /\ M <= &D / &2 /\
        KK * (&16 * V) < eps * &D * (&D - &2 * M)
        ==> ?L. abc_count_budget p s D eps KK L M`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `FINITE(monomial_vars(abc_count_box s D)) /\
    FINITE {x:num#num->num | monomial_divides x (abc_count_box s D)} /\
    (!x:num#num->num. monomial_divides x (abc_count_box s D)
       ==> FINITE(monomial_vars x) /\
           monomial_vars x SUBSET abc_count_slot s)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q /\ r) ==> p /\ q /\ r`) THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[FINITE_SUBSET; ABC_COUNT_CONC_BOTH_FINITE;
        ABC_COUNT_CONC_SUPPORT_BOX];
      DISCH_TAC THEN ASM_REWRITE_TAC[MONOMIAL_FINITE_DIVISORS] THEN
      X_GEN_TAC `x:num#num->num` THEN DISCH_TAC THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP MONOMIAL_VARS_DIVISOR) THEN
      CONJ_TAC THENL [ASM_MESON_TAC[FINITE_SUBSET]; ALL_TAC] THEN
      TRANS_TAC SUBSET_TRANS `monomial_vars(abc_count_box s D)` THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC SUBSET_TRANS THEN
      EXISTS_TAC `{v:num#num | FST v < 2 /\ 0 < SND v /\ SND v < s}` THEN
      REWRITE_TAC[ABC_COUNT_CONC_SUPPORT_BOX; SUBSET; IN_ELIM_THM;
        abc_count_slot] THEN ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i:num#num. &0 <= abc_witt_wt p i /\ &0 <= abc_count_x_wt p i`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[abc_count_x_wt; abc_witt_wt; REAL_POW_LE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`abc_count_box s D`;
                 `{v:num#num | FST v < 2 /\ 0 < SND v /\ SND v < s}`;
                 `abc_witt_energy p:num#num->real`;
                 `abc_witt_wt p:num#num->real`; `R:real`]
    ABC_COUNT_TILT_MEAN) THEN
  ASM_SIMP_TAC[ABC_COUNT_CONC_BOTH_FINITE; ABC_COUNT_CONC_SUPPORT_BOX;
               ABC_COUNT_CONC_ENERGY_POS; ABC_COUNT_CONC_CENTER_TWICE] THEN
  DISCH_THEN(LABEL_TAC "hm") THEN
  SUBGOAL_THEN
   `!i. i IN {v:num#num | FST v < 2 /\ 0 < SND v /\ SND v < s} /\
        &0 < abc_count_x_wt p i
        ==> M <= &(abc_count_box s D i) * abc_count_x_wt p i`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `i:num#num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `abc_count_box s D i = s * D` SUBST1_TAC THENL
     [ASM_SIMP_TAC[ABC_COUNT_BOX_APPLY; abc_count_slot; IN_ELIM_THM;
       ARITH_RULE `0 < n ==> ~(n = 0)`];
      ALL_TAC] THEN
    SUBGOAL_THEN `&1 <= abc_count_x_wt p i` ASSUME_TAC THENL
     [ASM_SMT_TAC[abc_count_x_wt; abc_witt_wt; REAL_POW_LE_1]; ALL_TAC] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN
    SUBGOAL_THEN
     `&D <= &s * &D /\ &s * &D <= &s * &D * abc_count_x_wt p i`
    MP_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC(REAL_ARITH `&0 <= (&s - &1) * &D ==> &D <= &s * &D`) THEN
        MATCH_MP_TAC REAL_LE_MUL THEN
        REWRITE_TAC[REAL_POS; REAL_SUB_LE; REAL_OF_NUM_LE] THEN ASM_ARITH_TAC;
        MATCH_MP_TAC(REAL_ARITH
         `&0 <= (&s * &D) * (x - &1) ==> &s * &D <= &s * &D * x`) THEN
        ASM_SIMP_TAC[REAL_LE_MUL; REAL_POS; REAL_SUB_LE]];
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`abc_count_box s D`;
                 `{v:num#num | FST v < 2 /\ 0 < SND v /\ SND v < s}`;
                 `abc_witt_energy p:num#num->real`;
                 `abc_count_x_wt p`; `R:real`]
    ABC_COUNT_TILT_VARIANCE) THEN
  ASM_SIMP_TAC[ABC_COUNT_CONC_BOTH_FINITE; ABC_COUNT_CONC_SUPPORT_BOX;
               ABC_COUNT_CONC_ENERGY_POS] THEN
  DISCH_THEN(LABEL_TAC "hv") THEN
  SUBGOAL_THEN
   `&0 < sum {x:num#num->num | monomial_divides x (abc_count_box s D)}
          (\x. abc_count_tilt_mass (abc_witt_energy p) R x *
               (eps * &D * (&D - abc_witt_weight (abc_witt_wt p) x) -
                KK * (&16 * (abc_witt_weight (abc_count_x_wt p) x - M) pow
                  2)))`
  ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[REAL_ARITH
     `m * (e * d * (dd - wt) - k * (&16 * q)) =
      m * (e * d * (dd - &2 * M) - k * (&16 * V)) -
      e * d * (m * (wt - &2 * M)) - (k * &16) * (m * (q - V))`] THEN
    ASM_SIMP_TAC[SUM_SUB; SUM_LMUL] THEN
    MATCH_MP_TAC(REAL_ARITH
     `&0 < c /\ &0 <= (e * d) * --a /\ &0 <= k * --b
      ==> &0 < c - e * d * a - k * b`) THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SUM_POS_LT THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM_SMT_TAC[REAL_LE_MUL; abc_count_tilt_mass; REAL_EXP_POS_LE];
        EXISTS_TAC `abc_count_box s D` THEN
        ASM_SMT_TAC[MONOMIAL_DIVIDES_REFL; REAL_LT_MUL;
          abc_count_tilt_mass; REAL_EXP_POS_LT]];
      ASM_SMT_TAC[REAL_LE_MUL];
      ASM_SMT_TAC[REAL_LE_MUL]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`{x:num#num->num | monomial_divides x (abc_count_box s D)}`;
    `\x. eps * &D * (&D - abc_witt_weight (abc_witt_wt p) x) -
         KK * (&16 * (abc_witt_weight (abc_count_x_wt p) x - M) pow 2)`;
    `abc_witt_energy p:num#num->real`; `R:real`]
   ABC_COUNT_TILT_SUBLEVEL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `L:real`) THEN
  EXISTS_TAC `min L (&s * &D)` THEN
  ASM_REWRITE_TAC[abc_count_budget; REAL_ARITH `min a b <= b`] THEN
  TRANS_TAC REAL_LTE_TRANS `sum {x | x IN {x:num#num->num | monomial_divides x
    (abc_count_box s D)} /\ abc_witt_weight (abc_witt_energy p) x <= L} (\x.
    eps * &D * (&D - abc_witt_weight (abc_witt_wt p) x) - KK * (&16 *
    (abc_witt_weight (abc_count_x_wt p) x - M) pow 2))` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SUM_SUBSET THEN
  ASM_SIMP_TAC[FINITE_RESTRICT] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{x:num#num->num | monomial_divides x (abc_count_box s D)}` THEN
    ASM_REWRITE_TAC[abc_count_grid; SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
    REWRITE_TAC[abc_count_grid; IN_DIFF; IN_ELIM_THM] THEN
    X_GEN_TAC `x:num#num->num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `&D < abc_witt_weight (abc_witt_wt p) (x:num#num->num)`
    ASSUME_TAC THENL
     [SUBGOAL_THEN `&0 < &s` ASSUME_TAC THENL
       [REWRITE_TAC[REAL_OF_NUM_LT] THEN UNDISCH_TAC `2 <= s` THEN ARITH_TAC;
        ALL_TAC] THEN
      FIRST_ASSUM(fun th ->
        ONCE_REWRITE_TAC[GSYM(MATCH_MP REAL_LT_LMUL_EQ th)]) THEN
      ASM_SMT_TAC[ABC_COUNT_CONC_WEIGHT_ENERGY_LE];
      ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH
     `&0 <= (e * d) * (w - d) /\ &0 <= k
      ==> e * d * (d - w) - k <= &0`) THEN
    ASM_SMT_TAC[REAL_LE_MUL; REAL_LE_POW_2];
    REWRITE_TAC[abc_count_grid; IN_DIFF; IN_ELIM_THM] THEN
    MESON_TAC[REAL_ARITH `x <= min a b ==> x <= a`]]);;

(* ------------------------------------------------------------------------- *)
(* Choice of the tilt.                                                       *)
(* ------------------------------------------------------------------------- *)

let ABC_COUNT_EXISTS_BUDGET = prove
 (`!p s D eps KK.
        0 < p /\ 2 <= s /\ &0 < eps /\ eps <= &1 / &100 /\ &1 <= KK /\
        &120 * KK <= (eps * log(&s)) pow 2 /\
        s EXP 2 * p EXP (s - 1) <= D
        ==> ?L M. abc_count_budget p s D eps KK L M`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&1 < &s /\ &1 <= &s /\ &1 <= &p pow (s - 1)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT; REAL_OF_NUM_LE; REAL_OF_NUM_POW] THEN
    ASM_SMT_TAC[EXP_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `&s pow 2 * &p pow (s - 1) <= &D` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_MUL; REAL_OF_NUM_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&1 <= &s * &p pow (s - 1) /\ &1 <= &s pow 2 * &p pow (s - 1)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN
    GEN_REWRITE_TAC LAND_CONV [REAL_ARITH `&1 = &1 * &1`] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SMT_TAC[REAL_POW_LE_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < log(&s)` ASSUME_TAC THENL
   [MATCH_MP_TAC LOG_POS_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&1000 <= eps * &s` ASSUME_TAC THENL
   [SUBGOAL_THEN `&60 <= eps pow 2 * &s` ASSUME_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `eps pow 2 * (log(&s) pow 2 / &2)` THEN
      ASM_SMT_TAC[REAL_LE_LMUL; REAL_LE_POW_2; ABC_COUNT_TILT_EXP_QUADRATIC;
        EXP_LOG];
      ALL_TAC] THEN
    MP_TAC(SPECL [`&1000`; `eps * &s`; `eps:real`] REAL_LE_LMUL_EQ) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1000 * (&s * &p pow (s - 1)) <= eps * &D` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `eps * (&s pow 2 * &p pow (s - 1))` THEN
    CONJ_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `(eps * &s) * (&s * &p pow (s - 1))` THEN
      ASM_SMT_TAC[REAL_LE_RMUL];
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]];
    ALL_TAC] THEN
  ABBREV_TAC `H = sum(1..s-1) (\j. inv(&j))` THEN
  SUBGOAL_THEN `log(&s) <= H` ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_COUNT_CONC_LOG_LE_H]; ALL_TAC] THEN
  ABBREV_TAC `R = ((&1 / &2 - eps / &10) * &D) / H` THEN
  SUBGOAL_THEN `&0 < R /\ R * H = (&1 / &2 - eps / &10) * &D`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_DIV; REAL_LT_MUL; REAL_DIV_RMUL]; ALL_TAC] THEN
  ABBREV_TAC
   `M = abc_count_tilt_center
          {v:num#num | FST v < 2 /\ 0 < SND v /\ SND v < s}
          (abc_witt_energy p) (abc_count_x_wt p) R` THEN
  SUBGOAL_THEN `M <= (&1 / &2 - eps / &10) * &D` ASSUME_TAC THENL
   [MP_TAC(SPEC_ALL ABC_COUNT_CONC_CENTER_UPPER) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(&1 / &2 - eps / &8) * &D <= M` ASSUME_TAC THENL
   [MP_TAC(SPEC_ALL ABC_COUNT_CONC_CENTER_LOWER) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `eps * log(&s) * R < eps * (&D / &2)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_LMUL THEN ASM_REWRITE_TAC[] THEN
    TRANS_TAC REAL_LET_TRANS `H * R` THEN ASM_SMT_TAC[REAL_LE_RMUL];
    ALL_TAC] THEN
  ABBREV_TAC
   `V = abc_count_tilt_variance_proxy
          {v:num#num | FST v < 2 /\ 0 < SND v /\ SND v < s}
          (abc_witt_energy p) (abc_count_x_wt p) R` THEN
  SUBGOAL_THEN `V <= &6 * R pow 2` ASSUME_TAC THENL
   [MP_TAC(SPEC_ALL ABC_COUNT_CONC_VARIANCE_UPPER) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `KK * (&16 * V) < eps * &D * (&D - &2 * M)` ASSUME_TAC THENL
   [SUBGOAL_THEN `KK * (&16 * V) <= KK * (&16 * (&6 * R pow 2))`
    ASSUME_TAC THENL [ASM_SMT_TAC[REAL_LE_LMUL]; ALL_TAC] THEN
    SUBGOAL_THEN `(&120 * KK) * R pow 2 <= (eps * log(&s)) pow 2 * R pow 2`
    ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_LE_POW_2];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(eps * log(&s) * R) pow 2 < (eps * (&D / &2)) pow 2`
    ASSUME_TAC THENL [ASM_SMT_TAC[REAL_POW_LT2; REAL_LE_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(eps * &D) * (eps * &D / &5) <= (eps * &D) * (&D - &2 * M)`
    ASSUME_TAC THENL [ASM_SMT_TAC[REAL_LE_LMUL]; ALL_TAC] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL ABC_COUNT_CONC_OF_TEMPERATURE) THEN
  ASM_SMT_TAC[]);;
