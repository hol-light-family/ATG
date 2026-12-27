(* ========================================================================= *)
(* The angular budget of low signals from pointwise overlap. If in each      *)
(* direction P all but at most n of the low signals have support at least    *)
(* 2 v |P| there, the budgets sum to at most 2 n C, where C bounds the       *)
(* coefficients (1 + h) / s; in particular each budget is at most            *)
(* 2 (1 + h) / s.                                                            *)
(*                                                                           *)
(*   RH_LOW_SUM_BUDGET_LE   the bound on the sum of the budgets              *)
(*   RH_LOW_BUDGET_LE       the bound on one budget                          *)
(*                                                                           *)
(* Encoding (RH/rh_comparison_low_signal.ml): low signals are a:rh_low with  *)
(* rh_low q Es a; their index set is a FINITE set J:I->bool with             *)
(* L:I->rh_low valid on J; the exceptional signals of a direction form a     *)
(* subset t of J (finite as J is) with CARD t <= n, and the i not in t       *)
(* range over J; the norm and the support are norm and                       *)
(* rh_pl_fun (rh_cell_support ...). Internal lemmas:                         *)
(* RH_COMPARISON_LOW_BUDGET_EQ (the budget as an angular integral),          *)
(* _INTEGRAND_LE (a bound on the integrand) and _INTEGRAND_ZERO (the         *)
(* integrand is zero where the support is at least 2 v |P|).                 *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_comparison_low_signal.ml";;
needs "RH/rh_angular_width.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_COMPARISON_LOW_BUDGET_INTEGRAL_SUM = prove
 (`!(J:I->bool) (f:I->real^2->real).
        FINITE J /\ (!i. i IN J ==> rh_angular_integrable (f i))
        ==> rh_angular_integrable (\P. sum J (\i. f i P)) /\
            rh_angular_integral (\P. sum J (\i. f i P)) =
            sum J (\i. rh_angular_integral (f i))`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  SPEC_TAC(`J:I->bool`,`J:I->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[SUM_CLAUSES; NOT_IN_EMPTY] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[RH_ANGULAR_INTEGRAL_CONST; REAL_MUL_RZERO];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SUM_CLAUSES] THEN
  ASM_SMT_TAC[RH_ANGULAR_INTEGRAL_ADD]);;

let RH_COMPARISON_LOW_BUDGET_CONTINUOUS = prove
 (`!v (K:real^2->bool).
        continuous_map (euclidean,euclideanreal)
          (\P:real^2. max (&2 * v * P$1 - rh_pl_fun (rh_cell_support K) P)
                          (&0))`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_REAL_MAX THEN
  REWRITE_TAC[CONTINUOUS_MAP_REAL_CONST] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_REAL_SUB THEN
  ASM_SIMP_TAC[RH_PL_CONTINUOUS; ETA_AX; CONTINUOUS_MAP_REAL_LMUL;
    CONTINUOUS_MAP_EUCLIDEAN_COMPONENT; CONTINUOUS_MAP_ID]);;

let RH_COMPARISON_LOW_BUDGET_HORIZONTAL = prove
 (`rh_angular_integrable (\P:real^2. max (P$1) (&0)) /\
   rh_angular_integral (\P:real^2. max (P$1) (&0)) = &1`,
  CONJ_TAC THENL
   [ASM_SMT_TAC[RH_CONTINUOUS_INTEGRABLE_ANGULAR; CONTINUOUS_MAP_REAL_MAX;
     CONTINUOUS_MAP_REAL_CONST; CONTINUOUS_MAP_EUCLIDEAN_COMPONENT;
     CONTINUOUS_MAP_ID];
    MP_TAC(ISPEC `rh_axis` RH_INTEGRAL_POS_PART_INNER_ANGULAR) THEN
    REWRITE_TAC[RH_AXIS_INNER; RH_NORM_AXIS]]);;

let RH_COMPARISON_LOW_BUDGET_EQ = prove
 (`!q Es (a:rh_low).
        rh_low q Es a
        ==> rh_angular_integrable
              (\P. (&1 + rh_low_h a) / rh_low_s a *
                   (max (&2 * rh_low_v a * P$1 -
                         rh_pl_fun (rh_cell_support (rh_low_cell a)) P) (&0) /
                    rh_low_v a)) /\
            rh_low_budget a =
            rh_angular_integral
              (\P. (&1 + rh_low_h a) / rh_low_s a *
                   (max (&2 * rh_low_v a * P$1 -
                         rh_pl_fun (rh_cell_support (rh_low_cell a)) P) (&0) /
                    rh_low_v a))`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `g = \P:real^2. max (&2 * rh_low_v a * P$1 -
                     rh_pl_fun (rh_cell_support (rh_low_cell a)) P) (&0)` THEN
  SUBGOAL_THEN `rh_angular_integrable g` ASSUME_TAC THENL
   [EXPAND_TAC "g" THEN MATCH_MP_TAC RH_CONTINUOUS_INTEGRABLE_ANGULAR THEN
    REWRITE_TAC[RH_COMPARISON_LOW_BUDGET_CONTINUOUS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\P:real^2. (&1 + rh_low_h a) / rh_low_s a *
       (max (&2 * rh_low_v a * P$1 -
             rh_pl_fun (rh_cell_support (rh_low_cell a)) P) (&0) /
        rh_low_v a)) =
    (\P. ((&1 + rh_low_h a) / rh_low_s a * inv(rh_low_v a)) * g P)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_ANGULAR_INTEGRAL_CMUL; rh_low_budget]);;

let RH_COMPARISON_LOW_BUDGET_INTEGRAND_LE = prove
 (`!q Es (a:rh_low) C P.
        rh_low q Es a /\ &0 <= C /\ (&1 + rh_low_h a) / rh_low_s a <= C
        ==> (&1 + rh_low_h a) / rh_low_s a *
            (max (&2 * rh_low_v a * P$1 -
                  rh_pl_fun (rh_cell_support (rh_low_cell a)) P) (&0) /
             rh_low_v a) <= C * (&2 * max (P$1) (&0))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_low] THEN STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
    MP_TAC(ISPECL [`rh_low_cell a`; `P:real^2`]
      RH_CELL_SUPPORT_NONNEG_APPLY) THEN
    ASM_CASES_TAC `&0 <= (P:real^2)$1` THENL
     [ASM_SIMP_TAC[REAL_ARITH `&0 <= x ==> max x (&0) = x`] THEN
      ASM_SMT_TAC[REAL_LE_MUL];
      ASM_SIMP_TAC[REAL_ARITH `~(&0 <= x) ==> max x (&0) = &0`] THEN
      MP_TAC(ISPECL [`rh_low_v a`; `--((P:real^2)$1)`] REAL_LE_MUL) THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN ASM_REAL_ARITH_TAC]]);;

let RH_COMPARISON_LOW_BUDGET_INTEGRAND_ZERO = prove
 (`!q Es (a:rh_low) P.
        rh_low q Es a /\
        &2 * rh_low_v a * norm P <=
        rh_pl_fun (rh_cell_support (rh_low_cell a)) P
        ==> (&1 + rh_low_h a) / rh_low_s a *
            (max (&2 * rh_low_v a * P$1 -
                  rh_pl_fun (rh_cell_support (rh_low_cell a)) P) (&0) /
             rh_low_v a) = &0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_low] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`P:real^2`; `1`] COMPONENT_LE_NORM) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`rh_low_v a`; `(P:real^2)$1`; `norm(P:real^2)`]
    REAL_LE_LMUL) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

(* Budgets that are integrals of integrands bounded by C * 2 * max (P$1) 0,  *)
(* of which at most n do not vanish at any one point, sum to at most 2 n C.  *)

let RH_COMPARISON_LOW_BUDGET_SUM_LE = prove
 (`!(J:I->bool) (ig:I->real^2->real) bud n C.
        FINITE J /\
        (!i. i IN J ==> rh_angular_integrable (ig i)) /\
        (!i. i IN J ==> bud i = rh_angular_integral (ig i)) /\
        (!P. ?t. t SUBSET J /\ CARD t <= n /\
                 !i. i IN J /\ ~(i IN t) ==> ig i P = &0) /\
        &0 <= C /\
        (!i P. i IN J ==> ig i P <= C * (&2 * max (P$1) (&0)))
        ==> sum J bud <= &n * (C * &2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `sum J (bud:I->real) = sum J (\i. rh_angular_integral (ig i))`
  SUBST1_TAC THENL [MATCH_MP_TAC SUM_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `rh_angular_integral (\P. sum J (\i. (ig:I->real^2->real) i P))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RH_COMPARISON_LOW_BUDGET_INTEGRAL_SUM; REAL_LE_REFL];
    ALL_TAC] THEN
  MP_TAC RH_COMPARISON_LOW_BUDGET_HORIZONTAL THEN STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS
   `rh_angular_integral (\P:real^2. (&n * C * &2) * max (P$1) (&0))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_ANGULAR_INTEGRAL_MONO_AE THEN
    ASM_SIMP_TAC[RH_ANGULAR_INTEGRAL_CMUL;
                 RH_COMPARISON_LOW_BUDGET_INTEGRAL_SUM] THEN
    X_GEN_TAC `P:real^2` THEN DISCH_THEN(K ALL_TAC) THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `t:I->bool` STRIP_ASSUME_TAC o
      SPEC `P:real^2`) THEN
    SUBGOAL_THEN
     `sum J (\i. (ig:I->real^2->real) i P) = sum t (\i. ig i P)`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[SUM_SUPERSET];
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS
     `sum t (\i:I. C * (&2 * max ((P:real^2)$1) (&0)))` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[SUM_LE; FINITE_SUBSET];
      ALL_TAC] THEN
    ASM_SIMP_TAC[SUM_CONST; FINITE_SUBSET] THEN
    SUBGOAL_THEN `&0 <= C * &2 * max ((P:real^2)$1) (&0)` ASSUME_TAC THENL
     [ASM_SMT_TAC[REAL_LE_MUL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(&n * C * &2) * max ((P:real^2)$1) (&0) =
      &n * (C * &2 * max (P$1) (&0))` SUBST1_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_OF_NUM_LE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_ANGULAR_INTEGRAL_CMUL] THEN REAL_ARITH_TAC);;

let RH_LOW_SUM_BUDGET_LE = prove
 (`!q Es (J:I->bool) (L:I->rh_low) n C.
        FINITE J /\
        (!i. i IN J ==> rh_low q Es (L i)) /\
        (!P:real^2.
            ?t. t SUBSET J /\ CARD t <= n /\
                !i. i IN J /\ ~(i IN t)
                    ==> &2 * rh_low_v (L i) * norm P <=
                        rh_pl_fun (rh_cell_support (rh_low_cell (L i))) P) /\
        &0 <= C /\
        (!i. i IN J ==> (&1 + rh_low_h (L i)) / rh_low_s (L i) <= C)
        ==> sum J (\i. rh_low_budget (L i)) <= &n * (C * &2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `ig = \(i:I) (P:real^2).
          (&1 + rh_low_h (L i)) / rh_low_s (L i) *
          (max (&2 * rh_low_v (L i) * P$1 -
                rh_pl_fun (rh_cell_support (rh_low_cell (L i))) P) (&0) /
           rh_low_v (L i))` THEN
  MATCH_MP_TAC RH_COMPARISON_LOW_BUDGET_SUM_LE THEN
  EXISTS_TAC `ig:I->real^2->real` THEN ASM_REWRITE_TAC[] THEN
  ASM_SMT_TAC[RH_COMPARISON_LOW_BUDGET_EQ;
    RH_COMPARISON_LOW_BUDGET_INTEGRAND_ZERO;
    RH_COMPARISON_LOW_BUDGET_INTEGRAND_LE]);;

let RH_LOW_BUDGET_LE = prove
 (`!q Es (a:rh_low).
        rh_low q Es a
        ==> rh_low_budget a <= (&1 + rh_low_h a) / rh_low_s a * &2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`q:num`; `Es:idx->bool`; `{0}:num->bool`;
                 `\i:num. (a:rh_low)`; `1`;
                 `(&1 + rh_low_h a) / rh_low_s a`] RH_LOW_SUM_BUDGET_LE) THEN
  ASM_SMT_TAC[FINITE_SING; SUM_SING; CARD_SING; rh_low;
    REAL_LE_DIV]);;
