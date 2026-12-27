(* ========================================================================= *)
(* Real nonvanishing of the Riemann zeta function: zeta(x) < 0 for real      *)
(* 0 < x < 1, so zeta has no real zeros in the strip.                        *)
(*                                                                           *)
(* Proof: RIEMANN_ZETA_LIM of Multivariate/zeta.ml (zeta(s) is the limit of  *)
(* sum over m <= n of m^-s minus n^(1-s)/(1-s), for Re s > 0) and the        *)
(* convexity of exp give the bound Re zeta(x) <= 1 - 1/(1 - x)               *)
(* (RH_RIEMANN_ZETA_REAL_LE). The main statement is                          *)
(* RH_RIEMANN_ZETA_REAL_NE_ZERO.                                             *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)
(* Pruned for this repository: 5 of the 6 theorems of this file are kept.    *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Multivariate/zeta.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_ZETA_RIEMANN_REAL_STEP_LEMMA = prove
 (`!a e e' n. &0 < a /\ &0 < e /\ &0 < n /\
              e' / e <= a * (n - &1) / n + (&1 - a) * &1
              ==> e / n <= (e - e') / a`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
  UNDISCH_TAC `e' / e <= a * (n - &1) / n + (&1 - a) * &1` THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
  SUBGOAL_THEN `(a * (n - &1) / n + (&1 - a) * &1) * e = e - e / n * a:real`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < n` THEN CONV_TAC REAL_FIELD; REAL_ARITH_TAC]);;

let RH_ZETA_RIEMANN_REAL_STEP = prove
 (`!a m. &0 < a /\ a < &1 /\ 1 <= m
         ==> exp((a - &1) * log(&(m + 1))) <=
             (exp(a * log(&(m + 1))) - exp(a * log(&m))) / a`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `(:real)` REAL_CONVEX_ON_EXP) THEN
  REWRITE_TAC[real_convex_on; IN_UNIV] THEN
  DISCH_THEN(MP_TAC o SPECL [`log(&m) - log(&(m + 1))`; `&0`; `a:real`; `&1 - a`]) THEN
  REWRITE_TAC[REAL_MUL_RZERO; REAL_ADD_RID; REAL_EXP_0; REAL_EXP_SUB] THEN
  REWRITE_TAC[REAL_SUB_LDISTRIB; REAL_EXP_SUB; REAL_SUB_RDISTRIB; REAL_MUL_LID] THEN
  ASM_SMT_TAC[EXP_LOG; RH_ZETA_RIEMANN_REAL_STEP_LEMMA; REAL_EXP_POS_LT]);;

let RH_ZETA_RIEMANN_REAL_PARTIAL = prove
 (`!x n. &0 < x /\ x < &1 /\ 1 <= n
         ==> sum(1..n) (\m. exp(--x * log(&m))) -
             exp((&1 - x) * log(&n)) / (&1 - x) <= &1 - &1 / (&1 - x)`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  REPEAT DISCH_TAC THEN
  INDUCT_TAC THEN ASM_SMT_TAC[SUM_SING_NUMSEG; LOG_1; REAL_EXP_0; SUM_CLAUSES_NUMSEG;
    RH_ZETA_RIEMANN_REAL_STEP]);;

let RH_RIEMANN_ZETA_REAL_LE = prove
 (`!x. &0 < x /\ x < &1
       ==> Re(riemann_zeta(Cx x)) <= &1 - &1 / (&1 - x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `Cx x` RIEMANN_ZETA_LIM) THEN
  ASM_REWRITE_TAC[RE_CX; CX_INJ] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN DISCH_TAC THEN
  REWRITE_TAC[RE_DEF] THEN
  MATCH_MP_TAC(ISPEC `sequentially` LIM_COMPONENT_UBOUND) THEN
  EXISTS_TAC `\n. vsum(1..n) (\m. Cx(&1) / Cx(&m) cpow Cx x) -
                  Cx(&n) cpow (Cx(&1) - Cx x) / (Cx(&1) - Cx x)` THEN
  ASM_REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY; DIMINDEX_2; ARITH;
    EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `1` THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN REWRITE_TAC[GSYM RE_DEF] THEN
  SUBGOAL_THEN
   `!m. 1 <= m ==> Cx(&1) / Cx(&m) cpow Cx x = Cx(exp(--x * log(&m))) /\
                   Cx(&m) cpow (Cx(&1) - Cx x) = Cx(exp((&1 - x) * log(&m)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[CX_SUB; CPOW_REAL_REAL; REAL_CX; RE_CX; CX_DIV; REAL_EXP_NEG;
     real_div];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RE_SUB; RE_VSUM; FINITE_NUMSEG; RE_CX; GSYM CX_SUB; RE_DIV_CX] THEN
  MATCH_MP_TAC RH_ZETA_RIEMANN_REAL_PARTIAL THEN ASM_REWRITE_TAC[]);;

let RH_RIEMANN_ZETA_REAL_NE_ZERO = prove
 (`!x. &0 < x /\ x < &1 ==> ~(riemann_zeta(Cx x) = Cx(&0))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_RIEMANN_ZETA_REAL_LE) THEN
  ASM_REWRITE_TAC[RE_CX] THEN
  SUBGOAL_THEN `&1 < &1 / (&1 - x)` (fun th -> MP_TAC th THEN REAL_ARITH_TAC) THEN
  ASM_SIMP_TAC[REAL_LT_RDIV_EQ; REAL_SUB_LT] THEN ASM_REAL_ARITH_TAC);;
