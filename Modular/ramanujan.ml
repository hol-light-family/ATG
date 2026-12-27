(* ========================================================================= *)
(* The Ramanujan tau function: the coefficients of the q-expansion of the    *)
(* discriminant, which are integers.                                         *)
(*                                                                           *)
(*   ramanujan_tau n   the coefficient of q^n, q = nome (&1) z, in the       *)
(*                     q-expansion of modular_discriminant, as an integer.   *)
(*                                                                           *)
(* Write Delta = modular_discriminant, E_k = eisenstein_e k, tau(n) =        *)
(* ramanujan_tau n and s_j(n) = divisor_sum j n, the sum of the j-th powers  *)
(* of the divisors of n. Main results:                                       *)
(*   RAMANUJAN_TAU: the q-coefficients of Delta are integers,                *)
(*     qcoefficient (&1) modular_discriminant n = Cx(real_of_int(tau(n))),   *)
(*     so that Delta(z) is the sum of the tau(n) q^n                         *)
(*     (MODULAR_DISCRIMINANT_QSERIES_RAMANUJAN_TAU); RAMANUJAN_TAU_0:        *)
(*     tau(0) = 0.                                                           *)
(*                                                                           *)
(* Method. Let A and B be the sums of the series s_3(n) q^n and              *)
(* s_5(n) q^n, so that E_4 = 1 + 240 A and E_6 = 1 - 504 B. Then the         *)
(* identity 1728 Delta = E_4^3 - E_6^2 (MODULAR_DISCRIMINANT_EISENSTEIN_E)   *)
(* reads                                                                     *)
(*                                                                           *)
(*   Delta = (5 A + 7 B) / 12 + 100 A^2 + 8000 A^3 - 147 B^2,                *)
(*                                                                           *)
(* where 12 divides 5 s_3(n) + 7 s_5(n) (DIVIDES_12_DIVISOR_SUM_3_5 below).  *)
(* The functions that are sums of q-series with integer coefficients on a    *)
(* half-plane are closed under sums, differences, integer multiples,         *)
(* products and powers (INTEGER_QSERIES_ADD, ..., INTEGER_QSERIES_POW), and  *)
(* their q-coefficients are integers (INTEGER_QSERIES_IMP_QCOEFFICIENT);     *)
(* these lemmas are in Multivariate/periodic_holomorphic.ml.                 *)
(* ========================================================================= *)
(* Pruned for this repository: 10 of the 21 theorems of this file are kept.  *)

needs "Modular/hecke.ml";;
needs "Modular/level_one.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The Ramanujan tau function: tau(n) is the coefficient of q^n in the       *)
(* q-expansion of the discriminant, which is an integer. With the sums A and *)
(* B of the series of the divisor_sum 3 n * q^n and divisor_sum 5 n * q^n    *)
(* (so that E_4 = 1 + 240 A and E_6 = 1 - 504 B), the discriminant is        *)
(* (5 A + 7 B) / 12 + 100 A^2 + 8000 A^3 - 147 B^2, where 12 divides         *)
(* 5 * divisor_sum 3 n + 7 * divisor_sum 5 n (DIVIDES_12_DIVISOR_SUM_3_5     *)
(* below), and sums, integer multiples, products and powers of q-series with *)
(* integer coefficients are again such series (the INTEGER_QSERIES lemmas of *)
(* Multivariate/periodic_holomorphic.ml).                                    *)
(* ------------------------------------------------------------------------- *)

let ramanujan_tau = new_definition
 `ramanujan_tau n =
        int_of_real(Re(qcoefficient (&1) modular_discriminant n))`;;

(* ------------------------------------------------------------------------- *)
(* The integrality of the coefficients. First, the number                    *)
(* 5 * divisor_sum 3 n + 7 * divisor_sum 5 n is divisible by 12              *)
(* (divisor_sum is in Library/multiplicative.ml).                            *)
(* ------------------------------------------------------------------------- *)

let DIVIDES_12_DIVISOR_SUM_3_5 = prove
 (`!n. 12 divides 5 * divisor_sum 3 n + 7 * divisor_sum 5 n`,
  GEN_TAC THEN ASM_CASES_TAC `n = 0` THENL
   [ASM_REWRITE_TAC[DIVISOR_SUM_0; MULT_CLAUSES; ADD_CLAUSES; DIVIDES_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `!d. 12 divides 5 * d EXP 3 + 7 * d EXP 5` ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[DIVIDES_MOD] THEN
    SUBGOAL_THEN
     `(5 * d EXP 3 + 7 * d EXP 5) MOD 12 =
      (5 * (d MOD 12) EXP 3 + 7 * (d MOD 12) EXP 5) MOD 12`
    SUBST1_TAC THENL
     [ONCE_REWRITE_TAC[GSYM MOD_ADD_MOD] THEN
      ONCE_REWRITE_TAC[GSYM MOD_MULT_RMOD] THEN REWRITE_TAC[MOD_EXP_MOD];
      ALL_TAC] THEN
    SUBGOAL_THEN `d MOD 12 < 12` MP_TAC THENL
     [REWRITE_TAC[MOD_LT_EQ] THEN ARITH_TAC; ALL_TAC] THEN
    SPEC_TAC(`d MOD 12`,`r:num`) THEN
    CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[divisor_sum; GSYM NSUM_LMUL] THEN
  ASM_SMT_TAC[NSUM_ADD; FINITE_DIVISORS; DIVIDES_NSUM]);;

let RAMANUJAN_TAU_LEMMA1 = prove
 (`!k z. &0 < Im z
         ==> ((\n. Cx(&(divisor_sum k n)) * nome (&1) z pow n) sums
              infsum (from 1)
                     (\n. Cx(&(divisor_sum k n)) * nome (&1) z pow n))
             (from 0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\n. Cx(&(divisor_sum k n)) * nome (&1) z pow n`;
    `infsum (from 1) (\n. Cx(&(divisor_sum k n)) * nome (&1) z pow n)`;
    `1`; `0`] SUMS_OFFSET_REV) THEN
  REWRITE_TAC[ARITH; VSUM_SING_NUMSEG; DIVISOR_SUM_0; COMPLEX_MUL_LZERO;
              COMPLEX_ADD_RID] THEN
  ASM_SMT_TAC[SUMS_INFSUM; SUMMABLE_DIVISOR_SUM_MUL_POW; NORM_NOME_LT_1]);;

let RAMANUJAN_TAU_LEMMA2 = prove
 (`!k. ?a. (!n. integer(a n)) /\
           !z. &0 < Im z
               ==> ((\n. Cx(a n) * nome (&1) z pow n) sums
                    infsum (from 1)
                           (\n. Cx(&(divisor_sum k n)) *
                                nome (&1) z pow n))
                   (from 0)`,
  GEN_TAC THEN EXISTS_TAC `\n. &(divisor_sum k n)` THEN
  SIMP_TAC[INTEGER_CLOSED; RAMANUJAN_TAU_LEMMA1]);;

let RAMANUJAN_TAU_LEMMA3 = prove
 (`?a. (!n. integer(a n)) /\
       !z. &0 < Im z
           ==> ((\n. Cx(a n) * nome (&1) z pow n) sums
                (Cx(&5) *
                 infsum (from 1)
                        (\n. Cx(&(divisor_sum 3 n)) * nome (&1) z pow n) +
                 Cx(&7) *
                 infsum (from 1)
                        (\n. Cx(&(divisor_sum 5 n)) * nome (&1) z pow n)) /
                Cx(&12))
               (from 0)`,
  X_CHOOSE_TAC `r:num->num`
   (REWRITE_RULE[divides; SKOLEM_THM] DIVIDES_12_DIVISOR_SUM_3_5) THEN
  EXISTS_TAC `\n. &((r:num->num) n)` THEN REWRITE_TAC[INTEGER_CLOSED] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN MATCH_MP_TAC SUMS_EQ THEN
  EXISTS_TAC
   `\n. (Cx(&5) * Cx(&(divisor_sum 3 n)) * nome (&1) z pow n +
         Cx(&7) * Cx(&(divisor_sum 5 n)) * nome (&1) z pow n) /
        Cx(&12)` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_ADD;
                GSYM REAL_OF_NUM_MUL; GSYM CX_INJ; CX_ADD; CX_MUL] THEN
    CONV_TAC COMPLEX_FIELD;
    MATCH_MP_TAC SERIES_COMPLEX_DIV THEN ASM_SIMP_TAC[SERIES_ADD;
      SERIES_COMPLEX_LMUL; RAMANUJAN_TAU_LEMMA1]]);;

let RAMANUJAN_TAU_LEMMA4 = prove
 (`!z. &0 < Im z
       ==> modular_discriminant z =
           (Cx(&5) *
            infsum (from 1)
                   (\n. Cx(&(divisor_sum 3 n)) * nome (&1) z pow n) +
            Cx(&7) *
            infsum (from 1)
                   (\n. Cx(&(divisor_sum 5 n)) * nome (&1) z pow n)) /
           Cx(&12) +
           Cx(&100) *
           infsum (from 1)
                  (\n. Cx(&(divisor_sum 3 n)) * nome (&1) z pow n) pow 2 +
           Cx(&8000) *
           infsum (from 1)
                  (\n. Cx(&(divisor_sum 3 n)) * nome (&1) z pow n) pow 3 -
           Cx(&147) *
           infsum (from 1)
                  (\n. Cx(&(divisor_sum 5 n)) * nome (&1) z pow n) pow 2`,
  REWRITE_TAC[GSYM IN_UPPER_HALFPLANE] THEN GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP MODULAR_DISCRIMINANT_EISENSTEIN_E) THEN
  REWRITE_TAC[EISENSTEIN_E_4; EISENSTEIN_E_6] THEN
  CONV_TAC COMPLEX_FIELD);;

let RAMANUJAN_TAU_LEMMA5 = prove
 (`!n. ?x. integer x /\ qcoefficient (&1) modular_discriminant n = Cx x`,
  MATCH_MP_TAC INTEGER_QSERIES_IMP_QCOEFFICIENT THEN
  EXISTS_TAC `&0:real` THEN SIMP_TAC[REAL_LT_01; RAMANUJAN_TAU_LEMMA4] THEN
  MATCH_MP_TAC INTEGER_QSERIES_ADD THEN
  CONJ_TAC THENL [ACCEPT_TAC RAMANUJAN_TAU_LEMMA3; ALL_TAC] THEN
  MATCH_MP_TAC INTEGER_QSERIES_ADD THEN ASM_SIMP_TAC[INTEGER_QSERIES_SUB;
    INTEGER_QSERIES_CMUL; INTEGER_CLOSED; INTEGER_QSERIES_POW; REAL_LT_01;
    RAMANUJAN_TAU_LEMMA2]);;

let RAMANUJAN_TAU = prove
 (`!n. qcoefficient (&1) modular_discriminant n =
       Cx(real_of_int(ramanujan_tau n))`,
  ASM_SMT_TAC[ramanujan_tau; RAMANUJAN_TAU_LEMMA5; RE_CX; int_rep]);;

let RAMANUJAN_TAU_0 = prove
 (`ramanujan_tau 0 = &0`,
  REWRITE_TAC[ramanujan_tau; QCOEFFICIENT_MODULAR_DISCRIMINANT_0; RE_CX;
              GSYM int_of_num]);;

let MODULAR_DISCRIMINANT_QSERIES_RAMANUJAN_TAU = prove
 (`!z. &0 < Im z
       ==> ((\n. Cx(real_of_int(ramanujan_tau n)) * nome (&1) z pow n) sums
            modular_discriminant z) (from 0)`,
  REWRITE_TAC[GSYM RAMANUJAN_TAU; MODULAR_DISCRIMINANT_QSERIES]);;
