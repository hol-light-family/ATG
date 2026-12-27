(* ========================================================================= *)
(* Level one: the Eisenstein series G_k, the quasi-modular E_2, and Delta.   *)
(*                                                                           *)
(* eisenstein_g k z is the sum of (cz+d)^-k over (c,d) in Z^2, taken as an   *)
(* unordered sum. It converges absolutely for k >= 3 (the library's          *)
(* FAMILY_SUMMABLE_EISENSTEIN_G). The q-expansion                            *)
(*   G_k = 2 zeta(k) + 2 (-2 pi i)^k/(k-1)! sum_{n>=1} sigma_{k-1}(n) q^n    *)
(* for even k >= 4 is EISENSTEIN_QEXPANSION (the library's                   *)
(* EISENSTEIN_G_QSERIES_SUMS).                                               *)
(*                                                                           *)
(* E_2 = 1 - 24 sum sigma(n) q^n is mf_e2.                                   *)
(* Delta = q exp(24 sum log(1 - q^n)) (MODULAR_DISCRIMINANT_LDELTA) has      *)
(* logarithmic derivative 2 pi i E_2 (HAS_COMPLEX_DERIVATIVE_DELTA, the      *)
(* library's HAS_COMPLEX_DERIVATIVE_MODULAR_DISCRIMINANT). Delta is a cusp   *)
(* form of weight 12 (DELTA_CUSP_FORM, the library's                         *)
(* MODULAR_DISCRIMINANT_CUSP_FORM); the q-expansion of Delta given here      *)
(* (DELTA_QEXPANSION) has leading coefficient 1 (DELTA_COEFF_1).             *)
(* ========================================================================= *)
(* Pruned for this repository: 19 of the 86 theorems of this file are kept.  *)

needs "FLT/mf_analysis.ml";;
let mf_level1_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* zetak k, the sum of the inv(n^k): for k >= 2 the series converges to it   *)
(* (ZETAK_SUMS) and it is riemann_zeta at k (RIEMANN_ZETA_NUM_ZETAK).        *)
(* ------------------------------------------------------------------------- *)

let zetak = new_definition
 `zetak k = real_infsum (from 1) (\n. inv(&n pow k))`;;

let ZETAK_SUMS = prove
 (`!k. 2 <= k ==> ((\n. inv(&n pow k)) real_sums zetak k) (from 0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[zetak] THEN
  MP_TAC(SPECL [`1`; `k:num`] REAL_SUMMABLE_ZETA_INTEGER) THEN
  ASM_REWRITE_TAC[GSYM REAL_SUMS_INFSUM] THEN
  DISCH_THEN(MP_TAC o SPEC `0` o MATCH_MP (REWRITE_RULE[IMP_CONJ]
    REAL_SUMS_OFFSET_REV)) THEN
  ASM_SIMP_TAC[ARITH; NUMSEG_SING; SUM_SING; REAL_POW_ZERO;
    ARITH_RULE `2 <= k ==> ~(k = 0)`; REAL_INV_0; REAL_ADD_RID]);;

let RIEMANN_ZETA_NUM_ZETAK = prove
 (`!k. 2 <= k ==> riemann_zeta(Cx(&k)) = Cx(zetak k)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SERIES_UNIQUE THEN
  MAP_EVERY EXISTS_TAC [`\n. inv(Cx(&n) pow k)`; `from 1`] THEN
  ASM_SIMP_TAC[RIEMANN_ZETA_NUM_SUMS] THEN
  MP_TAC(SPEC `k:num` ZETAK_SUMS) THEN ASM_REWRITE_TAC[REAL_SUMS_COMPLEX;
    o_DEF; CX_INV; CX_POW] THEN
  ASM_SMT_TAC[SUMS_OFFSET; VSUM_SING_NUMSEG;
    COMPLEX_POW_EQ_0; COMPLEX_INV_0; COMPLEX_SUB_RZERO]);;

(* The q-expansion of the Eisenstein series.                                 *)
(* The q-expansion and modularity of the Eisenstein series.                  *)
(* ------------------------------------------------------------------------- *)

let eiscoeff = new_definition
 `eiscoeff k n =
    if n = 0 then Cx(&2 * zetak k)
    else Cx(&2) * (--(Cx(&2) * Cx pi * ii)) pow k / Cx(&(FACT(k - 1))) *
         Cx(&(divisor_sum (k - 1) n))`;;

let EISENSTEIN_QEXPANSION = prove
 (`!k z. 4 <= k /\ EVEN k /\ z IN upper_halfplane
         ==> ((\n. eiscoeff k n * nome (&1) z pow n) sums eisenstein_g k z)
             (from 0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL EISENSTEIN_G_QSERIES_SUMS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GSYM IN_UPPER_HALFPLANE] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; eiscoeff] THEN X_GEN_TAC `n:num` THEN
  ASM_SIMP_TAC[RIEMANN_ZETA_NUM_ZETAK; ARITH_RULE `4 <= k ==> 2 <= k`;
               COMPLEX_POW_NEG; COMPLEX_POW_ONE; CX_MUL] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING);;

let mf_e2 = new_definition
 `mf_e2 z = Cx(&1) -
         Cx(&24) * infsum (from 1) (\n. Cx(&(divisor_sum 1 n)) * nome
             (&1) z pow n)`;;

let FACT_ONE = prove
 (`FACT 1 = 1`,
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The log-product L(w) = sum_{n>=1} log(1 - w^n) on the unit disc.          *)
(* ------------------------------------------------------------------------- *)

let ldelta = new_definition
 `ldelta w = infsum (from 1) (\n. clog(Cx(&1) - w pow n))`;;

let dldelta = new_definition
 `dldelta w =
    infsum (from 1) (\n. --(Cx(&n) * w pow (n - 1)) / (Cx(&1) - w pow n))`;;

let LDELTA_DERIVATIVE = prove
 (`!w. norm w < &1
       ==> ((\n. clog(Cx(&1) - w pow n)) sums ldelta w) (from 1) /\
           ((\n. --(Cx(&n) * w pow (n - 1)) / (Cx(&1) - w pow n)) sums
            dldelta w) (from 1) /\
           (ldelta has_complex_derivative dldelta w) (at w)`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP EULER_FUNCTION_LOG_SERIES) THEN
  REWRITE_TAC[GSYM SUMS_INFSUM; complex_div] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "neg" o BETA_RULE o MATCH_MP SERIES_NEG)
     ASSUME_TAC)) THEN
  SUBGOAL_THEN `ldelta = \q. infsum (from 1) (\n. clog(Cx(&1) - q pow n))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ldelta]; ALL_TAC] THEN
  ASM_SIMP_TAC[dldelta; complex_div; COMPLEX_MUL_LNEG; GSYM COMPLEX_MUL_ASSOC;
    INFSUM_UNIQUE]);;

(* ------------------------------------------------------------------------- *)
(* Delta = q exp(24 L(q)) and its logarithmic derivative 2 pi i E_2.         *)
(* ------------------------------------------------------------------------- *)

let MODULAR_DISCRIMINANT_LDELTA = prove
 (`!z. modular_discriminant z =
       nome (&1) z * cexp(Cx(&24) * ldelta(nome (&1) z))`,
  REWRITE_TAC[MODULAR_DISCRIMINANT_NOME_CEXP; ldelta]);;

let HAS_COMPLEX_DERIVATIVE_DELTA = prove
 (`!z. z IN upper_halfplane
       ==> (modular_discriminant has_complex_derivative
            (Cx(&2) * Cx pi * ii * mf_e2 z * modular_discriminant z)) (at z)`,
  REWRITE_TAC[IN_UPPER_HALFPLANE; mf_e2; GSYM EISENSTEIN_E_2;
              HAS_COMPLEX_DERIVATIVE_MODULAR_DISCRIMINANT]);;

(* ------------------------------------------------------------------------- *)
(* The q-expansion of Delta, and Delta as a cusp form of weight 12.          *)
(* ------------------------------------------------------------------------- *)

let deltag = new_definition
 `deltag w = w * cexp(Cx(&24) * ldelta w)`;;

let HAS_COMPLEX_DERIVATIVE_DELTAG = prove
 (`!w. norm w < &1
       ==> (deltag has_complex_derivative
            (w * (cexp(Cx(&24) * ldelta w) * (Cx(&24) * dldelta w)) +
             Cx(&1) * cexp(Cx(&24) * ldelta w))) (at w)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `deltag = \w. w * cexp(Cx(&24) * ldelta w)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; deltag]; ALL_TAC] THEN
  MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_MUL_AT THEN
  REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_ID] THEN
  MP_TAC(ISPECL [`\w. Cx(&24) * ldelta w`; `cexp`; `Cx(&24) * dldelta w`;
                 `cexp(Cx(&24) * ldelta w)`; `w:complex`]
    COMPLEX_DIFF_CHAIN_AT) THEN
  ASM_SIMP_TAC[o_DEF; HAS_COMPLEX_DERIVATIVE_CEXP;
    HAS_COMPLEX_DERIVATIVE_LMUL_AT; LDELTA_DERIVATIVE]);;

let HOLOMORPHIC_DELTAG = prove
 (`deltag holomorphic_on ball(Cx(&0),&1)`,
  SIMP_TAC[HOLOMORPHIC_ON_OPEN; OPEN_BALL; COMPLEX_IN_BALL_0] THEN
  MESON_TAC[HAS_COMPLEX_DERIVATIVE_DELTAG]);;

let DELTA_QEXPANSION = prove
 (`!z. z IN upper_halfplane
       ==> ((\n. higher_complex_derivative n deltag (Cx(&0)) /
                 Cx(&(FACT n)) * nome (&1) z pow n)
            sums modular_discriminant z) (from 0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`deltag`; `Cx(&0)`; `nome (&1) z`; `&1`]
    HOLOMORPHIC_POWER_SERIES) THEN
  ASM_SIMP_TAC[HOLOMORPHIC_DELTAG; COMPLEX_IN_BALL_0; NORM_QNOME_1_LT;
    COMPLEX_SUB_RZERO; deltag; MODULAR_DISCRIMINANT_LDELTA]);;

let DELTA_CUSP_FORM = prove
 (`cusp_form 12 (group_carrier modular_group) modular_discriminant`,
  REWRITE_TAC[cusp_form; MODULAR_DISCRIMINANT_CUSP_FORM]);;

let LDELTA_0 = prove
 (`ldelta(Cx(&0)) = Cx(&0)`,
  REWRITE_TAC[ldelta] THEN MATCH_MP_TAC INFSUM_UNIQUE THEN
  MATCH_MP_TAC SUMS_EQ THEN ASM_SMT_TAC[IN_FROM; COMPLEX_POW_ZERO;
    COMPLEX_SUB_RZERO; CLOG_1; COMPLEX_VEC_0; SERIES_0]);;

let DELTA_COEFF_1 = prove
 (`higher_complex_derivative 1 deltag (Cx(&0)) / Cx(&(FACT 1)) = Cx(&1)`,
  REWRITE_TAC[HIGHER_COMPLEX_DERIVATIVE_1; FACT_ONE; COMPLEX_DIV_1] THEN
  ASM_SMT_TAC[COMPLEX_DERIVATIVE_UNIQUE_AT;
    HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE; complex_differentiable;
    HAS_COMPLEX_DERIVATIVE_DELTAG; COMPLEX_NORM_0; LDELTA_0; COMPLEX_MUL_RZERO;
    CEXP_0; COMPLEX_MUL_LZERO; COMPLEX_ADD_LID; COMPLEX_MUL_LID]);;
the_interface := mf_level1_saved_interface;;
