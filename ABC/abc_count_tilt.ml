(* ========================================================================= *)
(* Exponentially tilted lattice points in a box. Mass proportional to        *)
(* exp(-energy/R) on the exponent vectors of a box is a product of           *)
(* independent truncated geometric laws. For a nonnegative linear statistic  *)
(* weight w, its tilted mean is bounded by the center given by complete      *)
(* geometric series (ABC_COUNT_TILT_MEAN), and its second moment about that  *)
(* center by the complete geometric variance once the box is large enough    *)
(* (ABC_COUNT_TILT_VARIANCE); both by a finite summation by parts. A real    *)
(* function with positive tilted sum has positive plain sum on some energy   *)
(* sublevel set (ABC_COUNT_TILT_SUBLEVEL).                                   *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Exponent vectors are functions x:V->num as in Library/ringtheory.ml     *)
(*   (monomials); a finite set of them is a set with FINITE. The weight of x *)
(*   for real weights w is abc_witt_weight w x of ABC/abc_witt_weight.ml,    *)
(*   the sum over monomial_vars x of the terms x(i) w(i) (this file loads    *)
(*   that file for the weight).                                              *)
(* - The box of the exponent vectors below N is the set of the x with        *)
(*   monomial_divides x N; it is finite when N has finite support, which     *)
(*   follows from the hypothesis monomial_vars N SUBSET t with FINITE t.     *)
(* - A finite set of variables is t:V->bool with FINITE t.                   *)
(* - The mass, the mean occupancy of one variable, the center and the        *)
(*   complete geometric variance are the constants abc_count_tilt_mass,      *)
(*   abc_count_tilt_mu, abc_count_tilt_center and                            *)
(*   abc_count_tilt_variance_proxy.                                          *)
(* - In ABC_COUNT_TILT_EXISTS_SLICE the slice is the set of the x IN s with  *)
(*   v a <= v x.                                                             *)
(* - ABC_COUNT_TILT_MASS_STEP, _FLUX, _STEIN_AT and _STEIN have the typing   *)
(*   hypothesis FINITE(monomial_vars x) where an exponent vector is a bound  *)
(*   variable.                                                               *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_witt_weight.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* A slice of positive sum.                                                  *)
(* ------------------------------------------------------------------------- *)

let ABC_COUNT_TILT_EXISTS_SLICE = prove
 (`!(s:A->bool) (f:A->real) (v:A->real).
        FINITE s /\ (!x. x IN s ==> &0 <= v x) /\
        &0 < sum s (\x. v x * f x)
        ==> ?a. a IN s /\ &0 < sum {x | x IN s /\ v a <= v x} f`,
  GEN_TAC THEN WF_INDUCT_TAC `CARD(s:A->bool)` THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(s:A->bool = {})` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUM_CLAUSES]; ALL_TAC] THEN
  MP_TAC(ISPEC `IMAGE (v:A->real) s` INF_FINITE_LEMMA) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY; EXISTS_IN_IMAGE;
               FORALL_IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC) THEN
  ASM_CASES_TAC `&0 < sum s (f:A->real)` THENL
   [EXISTS_TAC `b:A` THEN
    SUBGOAL_THEN `{x | x IN s /\ (v:A->real) b <= v x} = s`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `{x | x IN s /\ (v:A->real) b < v x}`) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[CARD_PSUBSET; PSUBSET]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`f:A->real`; `\x. (v:A->real) x - v b`]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_RESTRICT; IN_ELIM_THM; REAL_SUB_LE] THEN
    SUBGOAL_THEN
     `sum {x | x IN s /\ (v:A->real) b < v x} (\x. (v x - v b) * f x) =
      sum s (\x. (v x - v b) * f x)`
     SUBST1_TAC THENL [ASM_SMT_TAC[SUM_SUPERSET; REAL_LE_ANTISYM]; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_SUB_RDISTRIB; SUM_SUB; SUM_LMUL] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 < a /\ &0 <= b * --c ==> &0 < a - b * c`) THEN
    ASM_SMT_TAC[REAL_LE_MUL];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `a:A` THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_ELIM_THM]) THEN
  SUBGOAL_THEN
   `{x | x IN s /\ (v:A->real) a <= v x} =
    {x | (x IN s /\ v b < v x) /\ v a - v b <= v x - v b}`
   SUBST1_TAC THENL
   [ASM_SMT_TAC[];
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Definitions.                                                              *)
(* ------------------------------------------------------------------------- *)

let abc_count_tilt_mass = new_definition
 `abc_count_tilt_mass (energy:V->real) (R:real) (x:V->num) =
        exp(--(abc_witt_weight energy x / R))`;;

let abc_count_tilt_mu = new_definition
 `abc_count_tilt_mu (R:real) (e:real) = inv(exp(e / R) - &1)`;;

let abc_count_tilt_center = new_definition
 `abc_count_tilt_center (t:V->bool) (energy:V->real) (w:V->real) (R:real) =
        sum t (\i. abc_count_tilt_mu R (energy i) * w i)`;;

let abc_count_tilt_variance_proxy = new_definition
 `abc_count_tilt_variance_proxy (t:V->bool) (energy:V->real) (w:V->real)
                                (R:real) =
        sum t (\i. (abc_count_tilt_mu R (energy i) *
                    (abc_count_tilt_mu R (energy i) + &1)) * w i pow 2)`;;

(* ------------------------------------------------------------------------- *)
(* Energy sublevel sets.                                                     *)
(* ------------------------------------------------------------------------- *)

let ABC_COUNT_TILT_SUBLEVEL = prove
 (`!(box:(V->num)->bool) (f:(V->num)->real) (energy:V->real) (R:real).
        FINITE box /\ &0 < R /\
        &0 < sum box (\x. abc_count_tilt_mass energy R x * f x)
        ==> ?L. &0 < sum {x | x IN box /\ abc_witt_weight energy x <= L} f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`box:(V->num)->bool`; `f:(V->num)->real`;
                 `abc_count_tilt_mass (energy:V->real) R`]
         ABC_COUNT_TILT_EXISTS_SLICE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[abc_count_tilt_mass; REAL_EXP_POS_LE]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:V->num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `abc_witt_weight (energy:V->real) a` THEN
  SUBGOAL_THEN
   `{x | x IN box /\ abc_witt_weight (energy:V->real) x <=
                     abc_witt_weight energy a} =
    {x | x IN box /\ abc_count_tilt_mass energy R a <=
                     abc_count_tilt_mass energy R x}`
   (fun th -> ASM_REWRITE_TAC[th]) THEN
  ASM_SMT_TAC[abc_count_tilt_mass; REAL_EXP_MONO_LE;
    REAL_LE_NEG2; REAL_LE_DIV2_EQ]);;

(* ------------------------------------------------------------------------- *)
(* The mean occupancy of one variable.                                       *)
(* ------------------------------------------------------------------------- *)

let ABC_COUNT_TILT_MU_POS = prove
 (`!R e. &0 < R /\ &0 < e ==> &0 < abc_count_tilt_mu R e`,
  ASM_SMT_TAC[abc_count_tilt_mu; REAL_LT_INV_EQ; REAL_EXP_LT_1; REAL_LT_DIV]);;

let ABC_COUNT_TILT_ONE_ADD = prove
 (`!R e. &0 < R /\ &0 < e
         ==> abc_count_tilt_mu R e + &1 = abc_count_tilt_mu R e * exp(e / R)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_count_tilt_mu] THEN
  SUBGOAL_THEN `&1 < exp(e / R)` MP_TAC THENL
   [MATCH_MP_TAC REAL_EXP_LT_1 THEN ASM_SIMP_TAC[REAL_LT_DIV]; ALL_TAC] THEN
  SPEC_TAC(`exp(e / R)`,`E:real`) THEN GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(E - &1 = &0)` MP_TAC THENL
   [ASM_REAL_ARITH_TAC; CONV_TAC REAL_FIELD]);;

let ABC_COUNT_TILT_MU_LE = prove
 (`!R e. &0 < R /\ &0 < e ==> abc_count_tilt_mu R e <= R / e`,
  ASM_SMT_TAC[abc_count_tilt_mu; REAL_INV_DIV; REAL_LE_INV2; REAL_LT_DIV;
    REAL_EXP_LE_X]);;

let ABC_COUNT_TILT_LE_MU = prove
 (`!R e. &0 < R /\ &0 < e ==> R / e <= abc_count_tilt_mu R e + &1`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ABC_COUNT_TILT_ONE_ADD;
    abc_count_tilt_mu] THEN
  SUBGOAL_THEN `R / e = inv(e / R)` SUBST1_TAC THENL
   [REWRITE_TAC[REAL_INV_DIV]; ALL_TAC] THEN
  MP_TAC(SPEC `--(e / R)` REAL_EXP_LE_X) THEN REWRITE_TAC[REAL_EXP_NEG] THEN
  SUBGOAL_THEN `&0 < e / R /\ &1 < exp(e / R)` MP_TAC THENL
   [ASM_SMT_TAC[REAL_LT_DIV; REAL_EXP_LT_1]; ALL_TAC] THEN
  SPEC_TAC(`exp(e / R)`,`E:real`) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `inv(inv(E - &1) * E) = &1 - inv E` ASSUME_TAC THENL
   [SUBGOAL_THEN `~(E = &0) /\ ~(E - &1 = &0)` MP_TAC THENL
     [ASM_REAL_ARITH_TAC; CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_INV_INV; REAL_LE_INV2; REAL_INV_LT_1]);;

let ABC_COUNT_TILT_EXP_QUADRATIC = prove
 (`!x. &0 <= x ==> &1 + x + x pow 2 / &2 <= exp x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\t. exp t - &1 - t - t pow 2 / &2`; `\t. exp t - &1 - t`;
                 `{t:real | &0 <= t}`; `&0`; `x:real`]
         HAS_REAL_DERIVATIVE_INCREASING_IMP) THEN
  REWRITE_TAC[IN_ELIM_THM; REAL_EXP_0; IS_REALINTERVAL_CLAUSES] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `t:real` THEN DISCH_TAC THEN
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
      MP_TAC(REAL_DIFF_CONV
        `((\t. exp t - &1 - t - t pow 2 / &2) has_real_derivative f')
         (atreal t)`) THEN
      ASM_SMT_TAC[];
      ASM_SMT_TAC[REAL_EXP_LE_X]];
    REAL_ARITH_TAC]);;

let ABC_COUNT_TILT_MU_VAR_LE = prove
 (`!R e. &0 < R /\ &0 < e
         ==> abc_count_tilt_mu R e * (abc_count_tilt_mu R e + &1)
             <= &3 * (R / e) pow 2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL ABC_COUNT_TILT_MU_LE) THEN
  MP_TAC(SPEC_ALL ABC_COUNT_TILT_MU_POS) THEN
  SUBGOAL_THEN `abc_count_tilt_mu R e <= &2 * (R / e) pow 2` MP_TAC THENL
   [REWRITE_TAC[abc_count_tilt_mu] THEN
    SUBGOAL_THEN `&2 * (R / e) pow 2 = inv((e / R) pow 2 / &2)` SUBST1_TAC THENL
     [SUBGOAL_THEN `~(R = &0) /\ ~(e = &0)` MP_TAC THENL
       [ASM_REAL_ARITH_TAC; CONV_TAC REAL_FIELD];
      ALL_TAC] THEN
    ASM_SMT_TAC[REAL_LE_INV2; ABC_COUNT_TILT_EXP_QUADRATIC; REAL_LT_DIV;
      REAL_POW_LT];
    ALL_TAC] THEN
  SPEC_TAC(`abc_count_tilt_mu R e`,`m:real`) THEN
  SPEC_TAC(`R / e`,`y:real`) THEN REPEAT GEN_TAC THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `m * m <= y pow 2` MP_TAC THENL
   [ASM_SMT_TAC[REAL_POW_2; REAL_LE_MUL2];
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* One step of the tilted mass.                                              *)
(* ------------------------------------------------------------------------- *)

let ABC_COUNT_TILT_WEIGHT_SUPERSET = prove
 (`!(w:V->real) m k.
        monomial_vars m SUBSET k
        ==> abc_witt_weight w m = sum k (\i. &(m i) * w i)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_witt_weight] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC SUM_SUPERSET THEN
  ASM_SIMP_TAC[monomial_vars; IN_ELIM_THM; REAL_MUL_LZERO]);;

let ABC_COUNT_TILT_WEIGHT_STEP = prove
 (`!(w:V->real) x i.
        FINITE(monomial_vars x)
        ==> abc_witt_weight w (monomial_mul x (monomial_var i)) =
            abc_witt_weight w x + w i`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`w:V->real`; `monomial_mul x (monomial_var (i:V))`;
                 `(i:V) INSERT monomial_vars x`]
         ABC_COUNT_TILT_WEIGHT_SUPERSET) THEN
  MP_TAC(ISPECL [`w:V->real`; `x:V->num`; `(i:V) INSERT monomial_vars x`]
         ABC_COUNT_TILT_WEIGHT_SUPERSET) THEN
  REWRITE_TAC[MONOMIAL_VARS_MUL; MONOMIAL_VARS_VAR] THEN
  ANTS_TAC THENL [SET_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ANTS_TAC THENL [SET_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[monomial_mul; monomial_var; GSYM REAL_OF_NUM_ADD;
              REAL_ADD_RDISTRIB] THEN
  ASM_SIMP_TAC[SUM_ADD; FINITE_INSERT] THEN
  SUBGOAL_THEN
   `!v:V. &(if v = i then 1 else 0) * w v = if v = i then w i else &0`
   (fun th -> REWRITE_TAC[th])
  THENL
   [GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    REWRITE_TAC[SUM_DELTA; IN_INSERT]]);;

let ABC_COUNT_TILT_MASS_STEP = prove
 (`!(energy:V->real) R (i:V) (x:V->num).
        FINITE(monomial_vars x) /\ &0 < R /\ &0 < energy i
        ==> abc_count_tilt_mass energy R (monomial_mul x (monomial_var i)) *
            (abc_count_tilt_mu R (energy i) + &1) =
            abc_count_tilt_mass energy R x * abc_count_tilt_mu R (energy i)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ABC_COUNT_TILT_ONE_ADD;
    abc_count_tilt_mass; ABC_COUNT_TILT_WEIGHT_STEP; real_div;
    REAL_ADD_RDISTRIB; REAL_NEG_ADD; REAL_EXP_ADD] THEN
  MP_TAC(SPEC `energy (i:V) * inv R` REAL_EXP_NEG_MUL) THEN
  CONV_TAC REAL_RING);;

(* ------------------------------------------------------------------------- *)
(* Telescoping on the rows of a box (ABC_COUNT_TILT_FLUX) and the summation  *)
(* by parts in one coordinate (ABC_COUNT_TILT_STEIN_AT) and in all of them   *)
(* (ABC_COUNT_TILT_STEIN).                                                   *)
(* ------------------------------------------------------------------------- *)

let ABC_COUNT_TILT_BOX_FINITE = prove
 (`!(N:V->num) x.
        FINITE(monomial_vars N) /\ monomial_divides x N
        ==> FINITE(monomial_vars x)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
   (REWRITE_RULE[IMP_CONJ] FINITE_SUBSET)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[monomial_divides]) THEN
  REWRITE_TAC[monomial_vars; SUBSET; IN_ELIM_THM] THEN
  ASM_MESON_TAC[ARITH_RULE `x <= 0 ==> x = 0`]);;

let ABC_COUNT_TILT_FLUX = prove
 (`!(N:V->num) (i:V) (g:(V->num)->real).
        FINITE(monomial_vars N) /\
        (!x. FINITE(monomial_vars x) /\ x i = 0 ==> g x = &0) /\
        (!x. FINITE(monomial_vars x) /\ N i < x i ==> &0 <= g x)
        ==> sum {x | monomial_divides x N} g <=
            sum {x | monomial_divides x N}
                (\x. g(monomial_mul x (monomial_var i)))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `B = {x:V->num | monomial_divides x N}` THEN
  SUBGOAL_THEN `FINITE(B:(V->num)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "B" THEN ASM_REWRITE_TAC[MONOMIAL_FINITE_DIVISORS];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:V->num. x IN B ==> FINITE(monomial_vars x)`
   ASSUME_TAC THENL
   [EXPAND_TAC "B" THEN ASM_SIMP_TAC[IN_ELIM_THM; ABC_COUNT_TILT_BOX_FINITE];
    ALL_TAC] THEN
  ABBREV_TAC `h = \y:V->num. monomial_mul y (monomial_var i)` THEN
  ABBREV_TAC
   `C = {y:V->num | monomial_divides ((h:(V->num)->V->num) y) (N:V->num)}` THEN
  SUBGOAL_THEN `(C:(V->num)->bool) SUBSET B` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["B"; "C"; "h"] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; monomial_divides; monomial_mul] THEN
    MESON_TAC[ARITH_RULE `(a:num) + b <= c ==> a <= c`];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x y:V->num. (h:(V->num)->V->num) x = h y ==> x = y`
   ASSUME_TAC THENL [ASM_SMT_TAC[monomial_mul; FUN_EQ_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `sum B (g:(V->num)->real) = sum C (g o (h:(V->num)->V->num))`
   SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS `sum {x | x IN B /\ ~((x:V->num) i = 0)} g` THEN
    CONJ_TAC THENL [ASM_SMT_TAC[SUM_SUPERSET]; ALL_TAC] THEN
    SUBGOAL_THEN
     `{x | x IN B /\ ~((x:V->num) i = 0)} = IMAGE (h:(V->num)->V->num) C`
     SUBST1_TAC THENL [ALL_TAC; ASM_SMT_TAC[SUM_IMAGE]] THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `x:V->num` THEN EQ_TAC THENL
     [STRIP_TAC THEN EXISTS_TAC `monomial_div x (monomial_var (i:V))` THEN
      SUBGOAL_THEN
       `(h:(V->num)->V->num) (monomial_div x (monomial_var (i:V))) = x`
       ASSUME_TAC THENL
       [ASM_SMT_TAC[monomial_mul; monomial_div; monomial_var; FUN_EQ_THM];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "C" THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN UNDISCH_TAC `(x:V->num) IN B` THEN
      EXPAND_TAC "B" THEN REWRITE_TAC[IN_ELIM_THM];
      DISCH_THEN(X_CHOOSE_THEN `y:V->num` STRIP_ASSUME_TAC) THEN
      CONJ_TAC THENL
       [ASM SET_TAC[];
        ASM_SMT_TAC[monomial_mul; monomial_var]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x. (g:(V->num)->real) (monomial_mul x (monomial_var i))) =
    g o (h:(V->num)->V->num)`
   SUBST1_TAC THENL [EXPAND_TAC "h" THEN REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  MATCH_MP_TAC SUM_SUBSET THEN
  ASM_SIMP_TAC[FINITE_SUBSET;
               SET_RULE `(C:(V->num)->bool) SUBSET B ==> C DIFF B = {}`;
               NOT_IN_EMPTY] THEN
  REWRITE_TAC[IN_DIFF; o_THM] THEN X_GEN_TAC `y:V->num` THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
   [ASM_SMT_TAC[MONOMIAL_VARS_MUL; MONOMIAL_VARS_VAR; FINITE_UNION;
     FINITE_SING];
    ALL_TAC] THEN
  UNDISCH_TAC `~((y:V->num) IN C)` THEN UNDISCH_TAC `(y:V->num) IN B` THEN
  MAP_EVERY EXPAND_TAC ["B"; "C"; "h"] THEN
  ASM_SMT_TAC[monomial_divides; monomial_mul; monomial_var]);;

let ABC_COUNT_TILT_STEIN_AT = prove
 (`!(N:V->num) (energy:V->real) R (i:V) (f:(V->num)->real) d.
        FINITE(monomial_vars N) /\ &0 < R /\ &0 < energy i /\ &0 <= d /\
        (!x. FINITE(monomial_vars x)
             ==> f(monomial_mul x (monomial_var i)) = f x + d) /\
        (!x. FINITE(monomial_vars x) /\ N i < x i ==> &0 <= f x)
        ==> sum {x | monomial_divides x N}
              (\x. abc_count_tilt_mass energy R x *
                   ((&(x i) - abc_count_tilt_mu R (energy i)) * f x -
                    (d * abc_count_tilt_mu R (energy i)) *
                    (abc_count_tilt_mu R (energy i) + &1))) <= &0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`R:real`; `(energy:V->real) i`] ABC_COUNT_TILT_MU_POS) THEN
  MP_TAC(ISPECL [`energy:V->real`; `R:real`; `i:V`]
    ABC_COUNT_TILT_MASS_STEP) THEN
  SPEC_TAC(`abc_count_tilt_mu R ((energy:V->real) i)`,`m:real`) THEN
  GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`N:V->num`; `i:V`;
    `\x. (abc_count_tilt_mass (energy:V->real) R x * (m + &1)) *
         &((x:V->num) i) * ((f:(V->num)->real) x + d * m)`]
   ABC_COUNT_TILT_FLUX) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL;
     abc_count_tilt_mass; REAL_EXP_POS_LE];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (REAL_ARITH `a <= b ==> a - b <= &0`)) THEN
  ASM_SIMP_TAC[GSYM SUM_SUB; MONOMIAL_FINITE_DIVISORS] THEN
  MATCH_MP_TAC(REAL_ARITH `x = y ==> y <= &0 ==> x <= &0`) THEN
  ASM_SMT_TAC[SUM_EQ; ABC_COUNT_TILT_BOX_FINITE; monomial_mul;
    monomial_var]);;

let ABC_COUNT_TILT_STEIN = prove
 (`!(N:V->num) (t:V->bool) (energy:V->real) (w:V->real) R
    (f:(V->num)->real) d.
        FINITE t /\ monomial_vars N SUBSET t /\ &0 < R /\
        (!i. i IN t ==> &0 < energy i) /\ (!i. &0 <= w i) /\ &0 <= d /\
        (!i x. FINITE(monomial_vars x)
               ==> f(monomial_mul x (monomial_var i)) = f x + d * w i) /\
        (!i. i IN t /\ &0 < w i
             ==> !x. FINITE(monomial_vars x) /\ N i < x i ==> &0 <= f x)
        ==> sum {x | monomial_divides x N}
              (\x. abc_count_tilt_mass energy R x *
                   ((abc_witt_weight w x -
                     abc_count_tilt_center t energy w R) * f x -
                    d * abc_count_tilt_variance_proxy t energy w R)) <= &0`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(monomial_vars(N:V->num))` ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET]; ALL_TAC] THEN
  ABBREV_TAC `B = {x:V->num | monomial_divides x N}` THEN
  SUBGOAL_THEN `FINITE(B:(V->num)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "B" THEN ASM_REWRITE_TAC[MONOMIAL_FINITE_DIVISORS];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:V->num. x IN B ==> monomial_vars x SUBSET t`
   ASSUME_TAC THENL
   [EXPAND_TAC "B" THEN REWRITE_TAC[IN_ELIM_THM; monomial_divides] THEN
    X_GEN_TAC `x:V->num` THEN DISCH_TAC THEN
    TRANS_TAC SUBSET_TRANS `monomial_vars(N:V->num)` THEN
    ASM_REWRITE_TAC[monomial_vars; SUBSET; IN_ELIM_THM] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `sum B (\x:V->num. sum t (\i. w i *
       (abc_count_tilt_mass energy R x *
        ((&(x i) - abc_count_tilt_mu R (energy i)) * f x -
         ((d * w i) * abc_count_tilt_mu R (energy i)) *
         (abc_count_tilt_mu R (energy i) + &1)))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_EQ_IMP_LE THEN MATCH_MP_TAC SUM_EQ THEN
    X_GEN_TAC `x:V->num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`w:V->real`; `x:V->num`; `t:V->bool`]
       ABC_COUNT_TILT_WEIGHT_SUPERSET) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[abc_count_tilt_center; abc_count_tilt_variance_proxy;
      REAL_ARITH `w * (m * ((x - mu) * f - ((d * w) * mu) * (mu + &1))) = (m *
      f) * (x * w) - (m * f) * (mu * w) - (m * d) * ((mu * (mu + &1)) * w pow
      2)`] THEN
    ASM_SIMP_TAC[SUM_SUB; SUM_LMUL] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUM_SWAP o lhand o snd) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[SUM_LMUL] THEN
  TRANS_TAC REAL_LE_TRANS `sum t (\i:V. &0)` THEN
  CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[SUM_0; REAL_LE_REFL]] THEN
  MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `i:V` THEN DISCH_TAC THEN
  ASM_CASES_TAC `(w:V->real) i = &0` THEN
  ASM_REWRITE_TAC[REAL_MUL_LZERO; REAL_LE_REFL] THEN
  SUBGOAL_THEN `&0 < (w:V->real) i` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `&0 <= a * --b ==> a * b <= &0`) THEN
  MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `x <= &0 ==> &0 <= --x`) THEN
  EXPAND_TAC "B" THEN ASM_SIMP_TAC[ABC_COUNT_TILT_STEIN_AT; REAL_LE_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The mean and the variance bounds.                                         *)
(* ------------------------------------------------------------------------- *)

let ABC_COUNT_TILT_MEAN = prove
 (`!(N:V->num) (t:V->bool) (energy:V->real) (w:V->real) R.
        FINITE t /\ monomial_vars N SUBSET t /\ &0 < R /\
        (!i. i IN t ==> &0 < energy i) /\ (!i. &0 <= w i)
        ==> sum {x | monomial_divides x N}
              (\x. abc_count_tilt_mass energy R x *
                   (abc_witt_weight w x - abc_count_tilt_center t energy w R))
            <= &0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`N:V->num`; `t:V->bool`; `energy:V->real`; `w:V->real`;
                 `R:real`; `\x:V->num. &1`; `&0`] ABC_COUNT_TILT_STEIN) THEN
  ASM_REWRITE_TAC[REAL_MUL_LZERO; REAL_ADD_RID; REAL_POS; REAL_MUL_RID;
    REAL_SUB_RZERO]);;

let ABC_COUNT_TILT_VARIANCE = prove
 (`!(N:V->num) (t:V->bool) (energy:V->real) (w:V->real) R.
        FINITE t /\ monomial_vars N SUBSET t /\ &0 < R /\
        (!i. i IN t ==> &0 < energy i) /\ (!i. &0 <= w i) /\
        (!i. i IN t /\ &0 < w i
             ==> abc_count_tilt_center t energy w R <= &(N i) * w i)
        ==> sum {x | monomial_divides x N}
              (\x. abc_count_tilt_mass energy R x *
                   ((abc_witt_weight w x -
                     abc_count_tilt_center t energy w R) pow 2 -
                    abc_count_tilt_variance_proxy t energy w R)) <= &0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`N:V->num`; `t:V->bool`; `energy:V->real`; `w:V->real`;
                 `R:real`;
                 `\x:V->num. abc_witt_weight w x -
                             abc_count_tilt_center t energy w R`; `&1`]
         ABC_COUNT_TILT_STEIN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[REAL_POS; REAL_MUL_LID] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[ABC_COUNT_TILT_WEIGHT_STEP] THEN REAL_ARITH_TAC;
      X_GEN_TAC `i:V` THEN STRIP_TAC THEN X_GEN_TAC `x:V->num` THEN
      STRIP_TAC THEN REWRITE_TAC[REAL_SUB_LE] THEN
      TRANS_TAC REAL_LE_TRANS `&((N:V->num) i) * (w:V->real) i` THEN
      ASM_SIMP_TAC[] THEN
      TRANS_TAC REAL_LE_TRANS `&((x:V->num) i) * (w:V->real) i` THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[REAL_LE_RMUL; REAL_OF_NUM_LE; LT_IMP_LE];
        ALL_TAC] THEN
      REWRITE_TAC[abc_witt_weight] THEN
      SUBGOAL_THEN `(i:V) IN monomial_vars x` ASSUME_TAC THENL
       [REWRITE_TAC[monomial_vars; IN_ELIM_THM] THEN ASM_ARITH_TAC;
        ALL_TAC] THEN
      MP_TAC(ISPECL [`\i:V. &(x i) * w i`;
                     `monomial_vars(x:V->num)`; `i:V`] SUM_DELETE) THEN
      ASM_SMT_TAC[SUM_POS_LE; REAL_LE_MUL]];
    REWRITE_TAC[REAL_POW_2; REAL_MUL_LID]]);;
