(* ========================================================================= *)
(* The angular budget of low signals from pointwise overlap, for a general   *)
(* number field K. If in each direction P all but at most n of the low       *)
(* signals have support at least 2 v |P| there, the budgets sum to at most   *)
(* 2 n C, where C bounds the coefficients (1 + h) / s; in particular each    *)
(* budget is at most 2 (1 + h) / s. General version of                       *)
(* RH/rh_comparison_low_budget.ml.                                           *)
(*                                                                           *)
(*   ERH_LOW_SUM_BUDGET_LE   the bound on the sum of the budgets             *)
(*   ERH_LOW_BUDGET_LE       the bound on one budget                         *)
(*                                                                           *)
(* Encoding (RH/erh_comparison_low_signal.ml): low signals are               *)
(* a:(A)erh_low with erh_low kh Q Es a; their index set is a FINITE set      *)
(* J:I->bool with L:I->(A)erh_low valid on J; the exceptional signals of a   *)
(* direction form a subset t of J (finite as J is) with CARD t <= n, and     *)
(* the i not in t range over J; the norm and the support are norm and        *)
(* rh_pl_fun (rh_cell_support ...). The K-independent internal lemmas of     *)
(* RH/rh_comparison_low_budget.ml are reused. Internal lemmas:               *)
(* ERH_COMPARISON_LOW_BUDGET_EQ (the budget as an angular integral),         *)
(* _INTEGRAND_LE (a bound on the integrand) and _INTEGRAND_ZERO (the         *)
(* integrand is zero where the support is at least 2 v |P|).                 *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/erh_comparison_low_signal.ml";;
needs "RH/rh_angular_width.ml";;
needs "RH/rh_comparison_low_budget.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let ERH_COMPARISON_LOW_BUDGET_EQ = prove
 (`!(kh:A ring) (Q:(A)erh_digit_prime_data) Es (a:(A)erh_low).
        erh_low kh Q Es a
        ==> rh_angular_integrable
              (\P. (&1 + erh_low_h a) / erh_low_s a *
                   (max (&2 * erh_low_v a * P$1 -
                         rh_pl_fun (rh_cell_support (erh_low_cell a)) P) (&0) /
                    erh_low_v a)) /\
            erh_low_budget a =
            rh_angular_integral
              (\P. (&1 + erh_low_h a) / erh_low_s a *
                   (max (&2 * erh_low_v a * P$1 -
                         rh_pl_fun (rh_cell_support (erh_low_cell a)) P) (&0) /
                    erh_low_v a))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ABBREV_TAC `g = \P:real^2. max (&2 * erh_low_v (a:(A)erh_low) * P$1 -
                     rh_pl_fun (rh_cell_support (erh_low_cell (a:(A)erh_low))) P) (&0)` THEN
  SUBGOAL_THEN `rh_angular_integrable g` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_CONTINUOUS_INTEGRABLE_ANGULAR; RH_COMPARISON_LOW_BUDGET_CONTINUOUS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\P:real^2. (&1 + erh_low_h (a:(A)erh_low)) / erh_low_s (a:(A)erh_low) *
       (max (&2 * erh_low_v (a:(A)erh_low) * P$1 -
             rh_pl_fun (rh_cell_support (erh_low_cell (a:(A)erh_low))) P) (&0) /
        erh_low_v (a:(A)erh_low))) =
    (\P. ((&1 + erh_low_h (a:(A)erh_low)) / erh_low_s (a:(A)erh_low) * inv(erh_low_v (a:(A)erh_low))) * g P)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_ANGULAR_INTEGRAL_CMUL; erh_low_budget]);;

let ERH_COMPARISON_LOW_BUDGET_INTEGRAND_LE = prove
 (`!(kh:A ring) (Q:(A)erh_digit_prime_data) Es (a:(A)erh_low) C P.
        erh_low kh Q Es a /\ &0 <= C /\ (&1 + erh_low_h a) / erh_low_s a <= C
        ==> (&1 + erh_low_h a) / erh_low_s a *
            (max (&2 * erh_low_v a * P$1 -
                  rh_pl_fun (rh_cell_support (erh_low_cell a)) P) (&0) /
             erh_low_v a) <= C * (&2 * max (P$1) (&0))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[erh_low] THEN STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
    MP_TAC(ISPECL [`erh_low_cell (a:(A)erh_low)`; `P:real^2`]
      RH_CELL_SUPPORT_NONNEG_APPLY) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `&0 <= (P:real^2)$1` THENL
     [ASM_SIMP_TAC[REAL_ARITH `&0 <= x ==> max x (&0) = x`] THEN
      ASM_SMT_TAC[REAL_LE_MUL];
      ASM_SIMP_TAC[REAL_ARITH `~(&0 <= x) ==> max x (&0) = &0`] THEN
      MP_TAC(ISPECL [`erh_low_v (a:(A)erh_low)`; `--((P:real^2)$1)`] REAL_LE_MUL) THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN ASM_REAL_ARITH_TAC]]);;

let ERH_COMPARISON_LOW_BUDGET_INTEGRAND_ZERO = prove
 (`!(kh:A ring) (Q:(A)erh_digit_prime_data) Es (a:(A)erh_low) P.
        erh_low kh Q Es a /\
        &2 * erh_low_v a * norm P <=
        rh_pl_fun (rh_cell_support (erh_low_cell a)) P
        ==> (&1 + erh_low_h a) / erh_low_s a *
            (max (&2 * erh_low_v a * P$1 -
                  rh_pl_fun (rh_cell_support (erh_low_cell a)) P) (&0) /
             erh_low_v a) = &0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[erh_low] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`P:real^2`; `1`] COMPONENT_LE_NORM) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`erh_low_v (a:(A)erh_low)`; `(P:real^2)$1`; `norm(P:real^2)`]
    REAL_LE_LMUL) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let ERH_LOW_SUM_BUDGET_LE = prove
 (`!(kh:A ring) (Q:(A)erh_digit_prime_data) Es (J:I->bool)
    (L:I->(A)erh_low) n C.
        FINITE J /\
        (!i. i IN J ==> erh_low kh Q Es (L i)) /\
        (!P:real^2.
            ?t. t SUBSET J /\ CARD t <= n /\
                !i. i IN J /\ ~(i IN t)
                    ==> &2 * erh_low_v (L i) * norm P <=
                        rh_pl_fun (rh_cell_support (erh_low_cell (L i))) P) /\
        &0 <= C /\
        (!i. i IN J ==> (&1 + erh_low_h (L i)) / erh_low_s (L i) <= C)
        ==> sum J (\i. erh_low_budget (L i)) <= &n * (C * &2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `ig = \(i:I) (P:real^2).
          (&1 + erh_low_h ((L:I->(A)erh_low) i)) / erh_low_s ((L:I->(A)erh_low) i) *
          (max (&2 * erh_low_v ((L:I->(A)erh_low) i) * P$1 -
                rh_pl_fun (rh_cell_support (erh_low_cell ((L:I->(A)erh_low) i))) P) (&0) /
           erh_low_v ((L:I->(A)erh_low) i))` THEN
  MATCH_MP_TAC RH_COMPARISON_LOW_BUDGET_SUM_LE THEN
  EXISTS_TAC `ig:I->real^2->real` THEN ASM_SMT_TAC[ERH_COMPARISON_LOW_BUDGET_EQ;
    ERH_COMPARISON_LOW_BUDGET_INTEGRAND_ZERO; ERH_COMPARISON_LOW_BUDGET_INTEGRAND_LE]);;

let ERH_LOW_BUDGET_LE = prove
 (`!(kh:A ring) (Q:(A)erh_digit_prime_data) Es (a:(A)erh_low).
        erh_low kh Q Es a
        ==> erh_low_budget a <= (&1 + erh_low_h a) / erh_low_s a * &2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`kh:A ring`; `Q:(A)erh_digit_prime_data`; `Es:idx->bool`;
                 `{0}:num->bool`;
                 `\i:num. (a:(A)erh_low)`; `1`;
                 `(&1 + erh_low_h (a:(A)erh_low)) / erh_low_s (a:(A)erh_low)`] ERH_LOW_SUM_BUDGET_LE) THEN
  ASM_SMT_TAC[FINITE_SING; SUM_SING; CARD_SING; erh_low; REAL_LE_DIV]);;
