(* ========================================================================= *)
(* Eisenstein series of level one.                                           *)
(*                                                                           *)
(*   eisenstein_e k z   the normalized series E_k, defined for every k by    *)
(*                      its q-series                                         *)
(*                      1 - (2 k / B_k) sum_{n >= 1} sigma_{k-1}(n) q^n,     *)
(*                      with q = nome (&1) z = exp(2 pi i z), the Bernoulli  *)
(*                      number B_k = bernoulli k (&0) and                    *)
(*                      sigma_{k-1}(n) = divisor_sum (k - 1) n.              *)
(*   eisenstein_g k z   the sum of (c z + d)^-k over all pairs (c,d) of      *)
(*                      integers, as the sum of a family in the sense of     *)
(*                      Multivariate/family_sums.ml (the term for            *)
(*                      c = d = 0 is 0, since inv(Cx(&0)) = Cx(&0)).         *)
(*                                                                           *)
(* The series E_k, for every k (EISENSTEIN_E_QSERIES,                        *)
(* QCOEFFICIENT_EISENSTEIN_E): it is holomorphic on the upper half-plane     *)
(* and tends to 1 at +i oo (HOLOMORPHIC_ON_EISENSTEIN_E, LIM_EISENSTEIN_E).  *)
(* EISENSTEIN_E_4 and EISENSTEIN_E_6 are the cases E_4                       *)
(* = 1 + 240 sum sigma_3(n) q^n and E_6 = 1 - 504 sum sigma_5(n) q^n         *)
(* (QCOEFFICIENT_EISENSTEIN_E_2, _4, _6, _8 are the coefficients of          *)
(* E_2, E_4, E_6 and E_8 in closed form).                                    *)
(*                                                                           *)
(* The lattice sums G_k:                                                     *)
(*   FAMILY_SUMMABLE_EISENSTEIN_G: the family is summable for k >= 3 and z   *)
(*   off the real axis (FAMILY_SUMS_EISENSTEIN_G: its sum is eisenstein_g k  *)
(*   z).                                                                     *)
(*   EISENSTEIN_G_INVERSION, EISENSTEIN_G_FRACTIONAL_LINEAR: for k >= 3 and  *)
(*   z in the upper half-plane G_k(-1/z) = z^k G_k(z) and, for all matrices  *)
(*   of the modular group, G_k((a z + b) / (c z + d)) = (c z + d)^k G_k(z).  *)
(*   EISENSTEIN_G_QSERIES: for k >= 3 and Im z > 0, G_k(z) = (1 + (-1)^k)    *)
(*   (zeta(k) + (-2 pi i)^k / (k - 1)! sum_{n >= 1} sigma_{k-1}(n) q^n).     *)
(*   EISENSTEIN_G_EISENSTEIN_E: G_k = 2 zeta(k) E_k for even k >= 4.         *)
(*   EISENSTEIN_E_MODULAR_FORM, EISENSTEIN_E_INVERSION: E_k is a modular     *)
(*   form of weight k and level one for even k >= 4;                         *)
(*   EISENSTEIN_E_6_II: E_6 vanishes at i.                                   *)
(*                                                                           *)
(* The series E_2 is not a modular form: for z in the upper half-plane       *)
(*                                                                           *)
(*   EISENSTEIN_E_2_INVERSION:                                               *)
(*     E_2(-1/z) = z^2 E_2(z) - 6 i z / pi   (that is, + 12 z / (2 pi i))    *)
(*                                                                           *)
(* The second term is what makes the discriminant a modular form             *)
(* (Modular/discriminant.ml). It is there because the double series of the   *)
(* terms (c z + d)^-2 over the pairs of integers converges only              *)
(* conditionally: its two iterated sums exist, but they differ. With G(z) =  *)
(* (pi^2 / 3) E_2(z),                                                        *)
(*   EISENSTEIN_E_2_ROW_SUMS: the sums over d for fixed c (the rows) are a   *)
(*   summable family indexed by c, and its sum is G(z);                      *)
(*   EISENSTEIN_E_2_COLUMN_SYMMETRIC_SUMS: the sums over c for fixed d (the  *)
(*   columns), added up over d in symmetric order, have the sum              *)
(*   G(z) - 2 pi i / z.                                                      *)
(*                                                                           *)
(* Method for G_k. The terms are bounded by a multiple of max(|c|,|d|)^-k    *)
(* (NORM_LATTICE_POINT_LOWER_BOUND), so the family is summable for k >= 3    *)
(* (FAMILY_SUMMABLE_INT_PAIRS of Multivariate/family_sums.ml). A matrix of   *)
(* determinant 1 permutes the pairs of integers                              *)
(* (FAMILY_SUMS_INT_PAIRS_UNIMODULAR), which gives the transformation law.   *)
(* For the q-expansion the sum is taken by rows (FAMILY_SUMS_FST): the row c *)
(* = 0 is (1 + (-1)^k) zeta(k), the row c = n > 0 is given by the Lipschitz  *)
(* formula at n z, and the row c = -n is (-1)^k times the row c = n          *)
(* (EISENSTEIN_G_ROW_FAMILY_SUMS); the sum of the rows over n is a Lambert   *)
(* series (LAMBERT_SERIES_DIVISOR_SUM_POWERS). Euler's formula for zeta(k)   *)
(* at even k (RIEMANN_ZETA_EVEN_ALT) identifies the result with 2 zeta(k)    *)
(* E_k. A function with a q-series on the upper half-plane and the           *)
(* transformation law under z |-> -1/z is a modular form of level one        *)
(* (MODULAR_FORMS_LEVEL_ONE_QSERIES).                                        *)
(*                                                                           *)
(* Method for E_2 (the classical one, by the two orders of summation). The   *)
(* row c = 0 is 2 zeta(2) = pi^2 / 3 (FAMILY_SUMS_INV_POW_2_INT), and the    *)
(* rows c and -c are both equal to -4 pi^2 sum_{m >= 1} m q^(|c| m) by the   *)
(* Lipschitz formula (EISENSTEIN_E_2_INNER_SUMS); they add up to G(z) by     *)
(* LAMBERT_SERIES_DIVISOR_SUM_POWERS. Subtracting from each term the         *)
(* difference 1 / (c z + d) - 1 / (c z + d + 1) leaves the corrected term 1  *)
(* / ((c z + d)^2 (c z + d + 1)), of the order of max(|c|,|d|)^-3. So the    *)
(* corrected terms are a summable family over the pairs                      *)
(* (EISENSTEIN_E_2_FAMILY_SUMMABLE), and its two iterated sums agree. In     *)
(* each row the differences telescope to 0 in symmetric order                *)
(* (SYMMETRIC_SUMS_INV_SHIFT_TELESCOPE), so that the sum of the corrected    *)
(* family is the sum G(z) of the rows (EISENSTEIN_E_2_FAMILY_SUMS). In the   *)
(* column d the terms 1 / (c z + d) add up in symmetric order to (pi / z)    *)
(* cot(pi d / z) (CCOT_PI_SYMMETRIC_SUMS_LINEAR), and these values telescope *)
(* in d to -2 pi i / z, because cot(n u) tends to i as n tends to infinity   *)
(* when Im u < 0 (LIM_CCOT_IM_NEG_SEQUENTIALLY,                              *)
(* SYMMETRIC_SUMS_CCOT_TELESCOPE). This gives the sum of the columns.        *)
(* Finally (c (-1/z) + d)^2 = (d z - c)^2 / z^2, so the rows at -1/z are z^2 *)
(* times the columns at z (FAMILY_SUM_INV_POW_LINEAR_INVERSION), and the two *)
(* results together are the transformation law.                              *)
(*                                                                           *)
(* The proofs adapt FLT/mf_level1.ml to library definitions.                 *)
(* ========================================================================= *)
(* Pruned for this repository: 38 of the 54 theorems of this file are kept.  *)

needs "Modular/modular_forms.ml";;
needs "Multivariate/qseries.ml";;
needs "Multivariate/family_sums.ml";;
needs "Multivariate/zeta_functional_equation.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The normalized Eisenstein series E_k, defined for all k by its q-series   *)
(* 1 - (2 k / B_k) sum_{n >= 1} sigma_{k-1}(n) q^n, where B_k is the         *)
(* Bernoulli number bernoulli k (&0) and q = nome (&1) z. For even k >= 4    *)
(* it is a modular form of weight k (see below); E_2 is not.                 *)
(* ------------------------------------------------------------------------- *)

let eisenstein_e = new_definition
 `eisenstein_e k z =
        Cx(&1) - Cx(&2 * &k / bernoulli k (&0)) *
                 infsum (from 1)
                   (\n. Cx(&(divisor_sum (k - 1) n)) * nome (&1) z pow n)`;;

let EISENSTEIN_E_QSERIES = prove
 (`!k z. &0 < Im z
         ==> ((\n. (if n = 0 then Cx(&1)
                    else --Cx(&2 * &k / bernoulli k (&0)) *
                         Cx(&(divisor_sum (k - 1) n))) *
                   nome (&1) z pow n) sums eisenstein_e k z) (from 0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[eisenstein_e] THEN
  MP_TAC(ISPECL
   [`\n. (if n = 0 then Cx(&1)
          else --Cx(&2 * &k / bernoulli k (&0)) *
               Cx(&(divisor_sum (k - 1) n))) * nome (&1) z pow n`;
    `--Cx(&2 * &k / bernoulli k (&0)) *
     infsum (from 1) (\n. Cx(&(divisor_sum (k - 1) n)) * nome (&1) z pow n)`;
    `1`; `0`] SUMS_OFFSET_REV) THEN
  REWRITE_TAC[ARITH; VSUM_SING_NUMSEG; complex_pow; COMPLEX_MUL_RID] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC SUMS_EQ THEN
    EXISTS_TAC `\n. --Cx(&2 * &k / bernoulli k (&0)) *
                    Cx(&(divisor_sum (k - 1) n)) * nome (&1) z pow n` THEN
    CONJ_TAC THENL
     [SIMP_TAC[IN_FROM; ARITH_RULE `1 <= n ==> ~(n = 0)`; COMPLEX_MUL_ASSOC];
      MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN ASM_SMT_TAC[SUMS_INFSUM;
        SUMMABLE_DIVISOR_SUM_MUL_POW; NORM_NOME_LT_1]];
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    CONV_TAC COMPLEX_RING]);;

let QCOEFFICIENT_EISENSTEIN_E = prove
 (`!k n. qcoefficient (&1) (eisenstein_e k) n =
         if n = 0 then Cx(&1)
         else --Cx(&2 * &k / bernoulli k (&0)) *
              Cx(&(divisor_sum (k - 1) n))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL
   [`&1`; `eisenstein_e k`;
    `\n. if n = 0 then Cx(&1)
         else --Cx(&2 * &k / bernoulli k (&0)) *
              Cx(&(divisor_sum (k - 1) n))`; `&0`] QCOEFFICIENT_UNIQUE) THEN
  ASM_SMT_TAC[EISENSTEIN_E_QSERIES]);;

let HOLOMORPHIC_ON_EISENSTEIN_E = prove
 (`!k. eisenstein_e k holomorphic_on upper_halfplane`,
  GEN_TAC THEN REWRITE_TAC[upper_halfplane] THEN
  MATCH_MP_TAC QSERIES_IMP_HOLOMORPHIC THEN
  MAP_EVERY EXISTS_TAC
   [`&1`;
    `\n. if n = 0 then Cx(&1)
         else --Cx(&2 * &k / bernoulli k (&0)) *
              Cx(&(divisor_sum (k - 1) n))`] THEN
  REWRITE_TAC[REAL_LT_01; EISENSTEIN_E_QSERIES]);;

let LIM_EISENSTEIN_E = prove
 (`!k. (eisenstein_e k --> Cx(&1)) at_im_posinfinity`,
  GEN_TAC THEN
  MP_TAC(ISPECL
   [`&1`; `eisenstein_e k`;
    `\n. if n = 0 then Cx(&1)
         else --Cx(&2 * &k / bernoulli k (&0)) *
              Cx(&(divisor_sum (k - 1) n))`; `&0`] QSERIES_LIMIT) THEN
  REWRITE_TAC[REAL_LT_01; EISENSTEIN_E_QSERIES]);;

let EISENSTEIN_E_BOUNDED = prove
 (`!k. ?B. eventually (\z. norm(eisenstein_e k z) <= B) at_im_posinfinity`,
  ASM_SMT_TAC[LIM_IMP_EVENTUALLY_BOUNDED; LIM_EISENSTEIN_E]);;

(* ------------------------------------------------------------------------- *)
(* Two facts that combine the zeta function, the cotangent and sums over the *)
(* integers: the sum of the n^-k over all integers n other than 0 (in HOL:   *)
(* over all n, since inv(Cx(&0)) = Cx(&0)), with the value pi^2 / 3 for k =  *)
(* 2, and the telescoping sum of the differences cot(n u) - cot((n + 1) u),  *)
(* which is -2 i in symmetric order for Im u < 0.                            *)
(* ------------------------------------------------------------------------- *)

let RIEMANN_ZETA_NUM_FAMILY_SUMS = prove
 (`!k. 2 <= k
       ==> ((\n. inv(Cx(real_of_int n) pow k)) family_sums
            (Cx(&1) + (--Cx(&1)) pow k) * riemann_zeta(Cx(&k))) (:int)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:num`; `Cx(&0)`] FAMILY_SUMMABLE_INV_POW_SHIFT) THEN
  ASM_REWRITE_TAC[COMPLEX_ADD_LID] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[FAMILY_SUMS_SYMMETRIC_SUMS_EQ; SYMMETRIC_SUMS_SERIES_ALT;
    int_neg_th; int_of_num_th; CX_NEG; COMPLEX_POW_ZERO;
    ARITH_RULE `2 <= k ==> ~(k = 0)`; COMPLEX_INV_0; COMPLEX_SUB_RZERO] THEN
  FIRST_ASSUM(MP_TAC o SPEC `Cx(&1) + (--Cx(&1)) pow k` o
    MATCH_MP SERIES_COMPLEX_LMUL o MATCH_MP RIEMANN_ZETA_NUM_SUMS) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUMS_EQ) THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  SUBST1_TAC(COMPLEX_RING `--Cx(&n) = --Cx(&1) * Cx(&n)`) THEN
  REWRITE_TAC[COMPLEX_POW_MUL; COMPLEX_INV_MUL; GSYM COMPLEX_POW_INV;
              COMPLEX_INV_NEG; COMPLEX_INV_1] THEN
  CONV_TAC COMPLEX_RING);;

let SYMMETRIC_SUMS_CCOT_TELESCOPE = prove
 (`!u. Im u < &0
       ==> ((\n. ccos(Cx(real_of_int n) * u) / csin(Cx(real_of_int n) * u) -
                 ccos(Cx(real_of_int(n + &1)) * u) /
                 csin(Cx(real_of_int(n + &1)) * u))
            symmetric_sums --(Cx(&2) * ii)) (:int)`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[SYMMETRIC_SUMS_TELESCOPE; int_neg_th; int_add_th; int_of_num_th;
    REAL_OF_NUM_ADD] THEN
  SUBGOAL_THEN `--(Cx(&2) * ii) = --ii - ii` SUBST1_TAC THENL
   [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  MATCH_MP_TAC LIM_SUB THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `(\n. ccos(Cx(--(&n)) * u) / csin(Cx(--(&n)) * u)) =
      (\n. --(ccos(Cx(&n) * u) / csin(Cx(&n) * u)))`
    SUBST1_TAC THENL
     [REWRITE_TAC[CX_NEG; COMPLEX_MUL_LNEG; CCOS_NEG; CSIN_NEG;
                  complex_div; COMPLEX_INV_NEG; COMPLEX_MUL_RNEG];
      ASM_SIMP_TAC[LIM_NEG; LIM_CCOT_IM_NEG_SEQUENTIALLY]];
    ASM_SMT_TAC[SEQ_OFFSET; LIM_CCOT_IM_NEG_SEQUENTIALLY]]);;

let FAMILY_SUMS_INV_POW_2_INT = prove
 (`((\n. inv(Cx(real_of_int n) pow 2)) family_sums Cx(pi pow 2 / &3))
   (:int)`,
  MP_TAC(SPECL [`2`; `Cx(&0)`] FAMILY_SUMMABLE_INV_POW_SHIFT) THEN
  SIMP_TAC[LE_REFL; COMPLEX_ADD_LID; FAMILY_SUMS_SYMMETRIC_SUMS_EQ] THEN
  DISCH_THEN(K ALL_TAC) THEN
  REWRITE_TAC[SYMMETRIC_SUMS_SERIES_ALT; int_neg_th; int_of_num_th; CX_NEG;
    COMPLEX_POW_NEG; ARITH] THEN
  REWRITE_TAC[COMPLEX_POW_2; COMPLEX_MUL_LZERO; COMPLEX_INV_0;
              COMPLEX_SUB_RZERO] THEN
  MP_TAC(SPEC `1` REAL_SUMS_ZETA_EVEN) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC(ONCE_DEPTH_CONV BERNOULLI_CONV) THEN
  DISCH_THEN(MP_TAC o SPEC `&2` o MATCH_MP REAL_SERIES_LMUL) THEN
  REWRITE_TAC[REAL_SUMS_COMPLEX; o_DEF] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; CX_MUL; CX_INV; CX_POW; COMPLEX_POW_2] THEN
    CONV_TAC COMPLEX_RING;
    AP_TERM_TAC THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The Eisenstein series G_k as a sum over the lattice of all pairs of       *)
(* integers (c,d), summable for k >= 3 off the real axis.                    *)
(* ------------------------------------------------------------------------- *)

let eisenstein_g = new_definition
 `eisenstein_g k z =
        family_sum (:int#int)
          (\(c,d). inv((Cx(real_of_int c) * z + Cx(real_of_int d)) pow k))`;;

let FAMILY_SUMMABLE_EISENSTEIN_G = prove
 (`!k z. 3 <= k /\ ~(Im z = &0)
         ==> family_summable (:int#int)
              (\(c,d). inv((Cx(real_of_int c) * z + Cx(real_of_int d))
                           pow k))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUMMABLE_INT_PAIRS THEN
  MAP_EVERY EXISTS_TAC
   [`((&1 + &2 * norm(z:complex)) / abs(Im z)) pow k`; `k:num`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[int_eq; int_of_num_th] THEN DISCH_TAC THEN
  REWRITE_TAC[COMPLEX_NORM_INV; COMPLEX_NORM_POW; GSYM REAL_POW_INV;
              GSYM REAL_POW_MUL] THEN
  MATCH_MP_TAC REAL_POW_LE2 THEN ASM_SMT_TAC[REAL_LE_INV_EQ; NORM_POS_LE;
    NORM_LATTICE_POINT_LOWER_BOUND; REAL_MUL_POS_LT; real_div;
    REAL_LE_RDIV_EQ; REAL_LE_LDIV_EQ]);;

let FAMILY_SUMS_EISENSTEIN_G = prove
 (`!k z. 3 <= k /\ ~(Im z = &0)
         ==> ((\(c,d). inv((Cx(real_of_int c) * z + Cx(real_of_int d))
                           pow k))
              family_sums eisenstein_g k z) (:int#int)`,
  SIMP_TAC[eisenstein_g; FAMILY_SUMS_FAMILY_SUM;
           FAMILY_SUMMABLE_EISENSTEIN_G]);;

(* ------------------------------------------------------------------------- *)
(* The transformation under the modular group, by reindexing the family: a   *)
(* matrix with the rows (a,b) and (c,d) sends the term of the pair (m,n) at  *)
(* (a z + b) / (c z + d) to (c z + d)^k times the term of the pair           *)
(* (m a + n c,m b + n d) at z.                                               *)
(* ------------------------------------------------------------------------- *)

let EISENSTEIN_G_FRACTIONAL_LINEAR = prove
 (`!k g z. 3 <= k /\ g IN group_carrier modular_group /\
           z IN upper_halfplane
           ==> eisenstein_g k (fractional_linear g z) =
               automorphy_factor g z pow k * eisenstein_g k z`,
  GEN_TAC THEN
  REWRITE_TAC[FORALL_RING_MAT2; IN_MODULAR_GROUP_MAT2;
              IN_UPPER_HALFPLANE] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`ring_mat2 (a:int) b c d`; `z:complex`]
    AUTOMORPHY_FACTOR_NONZERO_MODULAR) THEN
  ASM_REWRITE_TAC[IN_MODULAR_GROUP_MAT2; IN_UPPER_HALFPLANE;
                  AUTOMORPHY_FACTOR_MAT2; FRACTIONAL_LINEAR_MAT2] THEN
  DISCH_TAC THEN GEN_REWRITE_TAC LAND_CONV [eisenstein_g] THEN
  MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
  MP_TAC(SPEC_ALL FAMILY_SUMS_EISENSTEIN_G) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_NZ] THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV
   [GSYM(MATCH_MP FAMILY_SUMS_INT_PAIRS_UNIMODULAR th)]) THEN
  DISCH_THEN(MP_TAC o
    SPEC `(Cx(real_of_int c) * z + Cx(real_of_int d)) pow k` o
    MATCH_MP FAMILY_SUMS_COMPLEX_LMUL) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] FAMILY_SUMS_EQ) THEN
  REWRITE_TAC[IN_UNIV; FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`m:int`; `n:int`] THEN
  REWRITE_TAC[int_add_th; int_mul_th; CX_ADD; CX_MUL] THEN
  SUBGOAL_THEN
   `Cx(real_of_int m) *
    (Cx(real_of_int a) * z + Cx(real_of_int b)) /
    (Cx(real_of_int c) * z + Cx(real_of_int d)) +
    Cx(real_of_int n) =
    ((Cx(real_of_int m) * Cx(real_of_int a) +
      Cx(real_of_int n) * Cx(real_of_int c)) * z +
     (Cx(real_of_int m) * Cx(real_of_int b) +
      Cx(real_of_int n) * Cx(real_of_int d))) /
    (Cx(real_of_int c) * z + Cx(real_of_int d))`
  SUBST1_TAC THENL
   [UNDISCH_TAC `~(Cx(real_of_int c) * z + Cx(real_of_int d) = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD;
    ASM_SMT_TAC[COMPLEX_POW_DIV; complex_div; COMPLEX_INV_MUL; COMPLEX_INV_INV;
      COMPLEX_MUL_SYM]]);;

let EISENSTEIN_G_INVERSION = prove
 (`!k z. 3 <= k /\ &0 < Im z
         ==> eisenstein_g k (--inv z) = z pow k * eisenstein_g k z`,
  ASM_SMT_TAC[EISENSTEIN_G_FRACTIONAL_LINEAR; MODULAR_GROUP_GENERATORS;
    IN_UPPER_HALFPLANE; FRACTIONAL_LINEAR_S; AUTOMORPHY_FACTOR_S]);;

(* ------------------------------------------------------------------------- *)
(* The q-expansion. The rows c = n and c = -n of the lattice sum, for n >= 1 *)
(* (also for k = 2), are given by the Lipschitz formula at n z; the sum over *)
(* n of the rows is a Lambert series.                                        *)
(* ------------------------------------------------------------------------- *)

let EISENSTEIN_G_ROW_FAMILY_SUMS = prove
 (`!k z n. 2 <= k /\ &0 < Im z /\ 1 <= n
           ==> ((\d. inv((Cx(&n) * z + Cx(real_of_int d)) pow k))
                family_sums
                (--(Cx(&2) * Cx pi * ii)) pow k / Cx(&(FACT(k - 1))) *
                infsum (from 1)
                  (\m. Cx(&m) pow (k - 1) * (nome (&1) z pow n) pow m))
               (:int) /\
               ((\d. inv((--Cx(&n) * z + Cx(real_of_int d)) pow k))
                family_sums
                (--Cx(&1)) pow k *
                (--(Cx(&2) * Cx pi * ii)) pow k / Cx(&(FACT(k - 1))) *
                infsum (from 1)
                  (\m. Cx(&m) pow (k - 1) * (nome (&1) z pow n) pow m))
               (:int)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`k:num`; `Cx(&n) * z`] LIPSCHITZ_FORMULA_FAMILY_SUMS) THEN
    ASM_REWRITE_TAC[IM_MUL_CX] THEN ANTS_TAC THENL
     [ASM_SMT_TAC[REAL_LT_MUL];
      ALL_TAC] THEN
    ASM_SIMP_TAC[NOME_POW; nome; COMPLEX_DIV_1];
    ASM_SIMP_TAC[FAMILY_SUMS_INV_POW_SHIFT_NEG; COMPLEX_MUL_LNEG]]);;

let EISENSTEIN_G_QSERIES = prove
 (`!k z. 3 <= k /\ &0 < Im z
         ==> eisenstein_g k z =
             (Cx(&1) + (--Cx(&1)) pow k) *
             (riemann_zeta(Cx(&k)) +
              (--(Cx(&2) * Cx pi * ii)) pow k / Cx(&(FACT(k - 1))) *
              infsum (from 1)
                (\n. Cx(&(divisor_sum (k - 1) n)) * nome (&1) z pow n))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `2 <= k` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(COMPLEX_RING
   `g - e * a = (e * c) * l ==> g:complex = e * (a + c * l)`) THEN
  MATCH_MP_TAC SERIES_UNIQUE THEN
  MAP_EVERY EXISTS_TAC
   [`\n. family_sum (:int)
           (\d. inv((Cx(&n) * z + Cx(real_of_int d)) pow k)) +
         family_sum (:int)
           (\d. inv((--Cx(&n) * z + Cx(real_of_int d)) pow k))`;
    `from 1`] THEN
  CONJ_TAC THENL
   [MP_TAC(SPEC `k:num` RIEMANN_ZETA_NUM_FAMILY_SUMS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP FAMILY_SUM_UNIQUE) THEN
    MP_TAC(ISPECL
     [`(:int)`; `(:int)`;
      `\(c:int,d:int).
          inv((Cx(real_of_int c) * z + Cx(real_of_int d)) pow k)`]
     FAMILY_SUMS_FST) THEN
    ASM_SIMP_TAC[CROSS_UNIV; FAMILY_SUMMABLE_EISENSTEIN_G; REAL_LT_IMP_NZ;
                 GSYM eisenstein_g] THEN
    DISCH_THEN(MP_TAC o MATCH_MP FAMILY_SUMS_INT_SERIES) THEN
    REWRITE_TAC[int_of_num_th; int_neg_th; CX_NEG; COMPLEX_MUL_LZERO;
                COMPLEX_ADD_LID];
    MP_TAC(SPECL [`k - 1`; `nome (&1) z`]
      LAMBERT_SERIES_DIVISOR_SUM_POWERS) THEN
    ASM_SIMP_TAC[NORM_NOME_LT_1; REAL_LT_01] THEN
    DISCH_THEN(MP_TAC o SPEC
     `(Cx(&1) + (--Cx(&1)) pow k) *
      (--(Cx(&2) * Cx pi * ii)) pow k / Cx(&(FACT(k - 1)))` o
     MATCH_MP SERIES_COMPLEX_LMUL) THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUMS_EQ) THEN
    X_GEN_TAC `n:num` THEN REWRITE_TAC[IN_FROM] THEN DISCH_TAC THEN
    MP_TAC(SPEC_ALL EISENSTEIN_G_ROW_FAMILY_SUMS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN(SUBST1_TAC o MATCH_MP FAMILY_SUM_UNIQUE)) THEN
    CONV_TAC COMPLEX_RING]);;

let EISENSTEIN_G_QSERIES_SUMS = prove
 (`!k z. 3 <= k /\ &0 < Im z
         ==> ((\n. (if n = 0
                    then (Cx(&1) + (--Cx(&1)) pow k) * riemann_zeta(Cx(&k))
                    else (Cx(&1) + (--Cx(&1)) pow k) *
                         (--(Cx(&2) * Cx pi * ii)) pow k /
                         Cx(&(FACT(k - 1))) *
                         Cx(&(divisor_sum (k - 1) n))) *
                   nome (&1) z pow n)
              sums eisenstein_g k z) (from 0)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[EISENSTEIN_G_QSERIES] THEN
  MP_TAC(ISPECL
   [`\n. (if n = 0
          then (Cx(&1) + (--Cx(&1)) pow k) * riemann_zeta(Cx(&k))
          else (Cx(&1) + (--Cx(&1)) pow k) *
               (--(Cx(&2) * Cx pi * ii)) pow k / Cx(&(FACT(k - 1))) *
               Cx(&(divisor_sum (k - 1) n))) *
         nome (&1) z pow n`;
    `((Cx(&1) + (--Cx(&1)) pow k) *
      (--(Cx(&2) * Cx pi * ii)) pow k / Cx(&(FACT(k - 1)))) *
     infsum (from 1) (\n. Cx(&(divisor_sum (k - 1) n)) * nome (&1) z pow n)`;
    `1`; `0`] SUMS_OFFSET_REV) THEN
  REWRITE_TAC[ARITH; VSUM_SING_NUMSEG; complex_pow; COMPLEX_MUL_RID] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC SUMS_EQ THEN
    EXISTS_TAC
     `\n. ((Cx(&1) + (--Cx(&1)) pow k) *
           (--(Cx(&2) * Cx pi * ii)) pow k / Cx(&(FACT(k - 1)))) *
          Cx(&(divisor_sum (k - 1) n)) * nome (&1) z pow n` THEN
    CONJ_TAC THENL
     [SIMP_TAC[IN_FROM; ARITH_RULE `1 <= n ==> ~(n = 0)`;
               COMPLEX_MUL_ASSOC];
      MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN REWRITE_TAC[SUMS_INFSUM] THEN
      MATCH_MP_TAC SUMMABLE_DIVISOR_SUM_MUL_POW THEN
      ASM_SIMP_TAC[NORM_NOME_LT_1; REAL_LT_01]];
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* The normalization: G_k = 2 zeta(k) E_k for even k >= 4, so that E_k is a  *)
(* modular form of weight k and level one.                                   *)
(* ------------------------------------------------------------------------- *)

let EISENSTEIN_G_EISENSTEIN_E = prove
 (`!k z. EVEN k /\ 4 <= k /\ &0 < Im z
         ==> eisenstein_g k z =
             Cx(&2) * riemann_zeta(Cx(&k)) * eisenstein_e k z`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[EISENSTEIN_G_QSERIES; ARITH_RULE `4 <= k ==> 3 <= k`;
               eisenstein_e; RIEMANN_ZETA_EVEN_ALT; COMPLEX_POW_NEG;
               COMPLEX_POW_ONE] THEN
  SUBGOAL_THEN `&(FACT k):real = &k * &(FACT(k - 1))` SUBST1_TAC THENL
   [ASM_SMT_TAC[REAL_OF_NUM_MUL; FACT];
    ALL_TAC] THEN
  REWRITE_TAC[CX_MUL; CX_DIV] THEN
  SUBGOAL_THEN
   `~(Cx(bernoulli k (&0)) = Cx(&0)) /\ ~(Cx(&k) = Cx(&0)) /\
    ~(Cx(&(FACT(k - 1))) = Cx(&0))`
  MP_TAC THENL
   [ASM_SMT_TAC[CX_INJ; BERNOULLI_NUMBER_EQ_0; FACT_NZ];
    CONV_TAC COMPLEX_FIELD]);;

let EISENSTEIN_E_INVERSION = prove
 (`!k z. EVEN k /\ 4 <= k /\ &0 < Im z
         ==> eisenstein_e k (--inv z) = z pow k * eisenstein_e k z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL EISENSTEIN_G_INVERSION) THEN
  SUBGOAL_THEN `&0 < Im(--inv z)` ASSUME_TAC THENL
   [ASM_SMT_TAC[FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE;
     MODULAR_GROUP_GENERATORS; IN_UPPER_HALFPLANE; FRACTIONAL_LINEAR_S];
    ALL_TAC] THEN
  ASM_SIMP_TAC[EISENSTEIN_G_EISENSTEIN_E;
               ARITH_RULE `4 <= k ==> 3 <= k`] THEN
  MP_TAC(SPEC `k:num` RIEMANN_ZETA_NUM_NONZERO) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; CONV_TAC COMPLEX_FIELD]);;

let EISENSTEIN_E_MODULAR_FORM = prove
 (`!k. EVEN k /\ 4 <= k
       ==> eisenstein_e k IN
           modular_forms (&k) (group_carrier modular_group)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULAR_FORMS_LEVEL_ONE_QSERIES THEN
  EXISTS_TAC
   `\n. if n = 0 then Cx(&1)
        else --Cx(&2 * &k / bernoulli k (&0)) *
             Cx(&(divisor_sum (k - 1) n))` THEN
  ASM_SIMP_TAC[IN_UPPER_HALFPLANE; EISENSTEIN_E_QSERIES;
               EISENSTEIN_E_INVERSION; COMPLEX_ZPOW_NUM]);;

(* ------------------------------------------------------------------------- *)
(* The cases E_4 and E_6 in closed form, from the Bernoulli numbers          *)
(* B_4 = -1/30 and B_6 = 1/42.                                               *)
(* ------------------------------------------------------------------------- *)

let EISENSTEIN_E_2 = prove
 (`!z. eisenstein_e 2 z =
       Cx(&1) - Cx(&24) *
       infsum (from 1) (\n. Cx(&(divisor_sum 1 n)) * nome (&1) z pow n)`,
  REWRITE_TAC[eisenstein_e; BERNOULLI_CONV `bernoulli 2 (&0)`] THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
  REWRITE_TAC[CX_NEG] THEN CONV_TAC COMPLEX_RING);;

let EISENSTEIN_E_4 = prove
 (`!z. eisenstein_e 4 z =
       Cx(&1) + Cx(&240) *
       infsum (from 1) (\n. Cx(&(divisor_sum 3 n)) * nome (&1) z pow n)`,
  REWRITE_TAC[eisenstein_e; BERNOULLI_CONV `bernoulli 4 (&0)`] THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
  REWRITE_TAC[CX_NEG] THEN CONV_TAC COMPLEX_RING);;

let EISENSTEIN_E_6 = prove
 (`!z. eisenstein_e 6 z =
       Cx(&1) - Cx(&504) *
       infsum (from 1) (\n. Cx(&(divisor_sum 5 n)) * nome (&1) z pow n)`,
  REWRITE_TAC[eisenstein_e; BERNOULLI_CONV `bernoulli 6 (&0)`] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The sums over d of the terms (c z + d)^-2 for a fixed integer c (the      *)
(* rows), with q = nome (&1) z: pi^2 / 3 for c = 0, and otherwise            *)
(* -4 pi^2 sum_{m >= 1} m q^(|c| m).                                         *)
(* ------------------------------------------------------------------------- *)

let EISENSTEIN_E_2_INNER_SUMS = prove
 (`!z c. &0 < Im z
         ==> ((\d. inv((Cx(real_of_int c) * z + Cx(real_of_int d)) pow 2))
              family_sums
              (if c = &0 then Cx(pi pow 2 / &3)
               else --(Cx(&4) * Cx pi pow 2) *
                    infsum (from 1)
                      (\m. Cx(&m) *
                           nome (&1) (Cx(abs(real_of_int c)) * z) pow m)))
             (:int)`,
  REPEAT STRIP_TAC THEN COND_CASES_TAC THENL
   [ASM_REWRITE_TAC[int_of_num_th; COMPLEX_MUL_LZERO; COMPLEX_ADD_LID;
                    FAMILY_SUMS_INV_POW_2_INT];
    ALL_TAC] THEN
  MP_TAC(SPECL [`2`; `Cx(abs(real_of_int c)) * z`]
    LIPSCHITZ_FORMULA_FAMILY_SUMS) THEN
  REWRITE_TAC[LE_REFL; IM_MUL_CX] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[REAL_LT_MUL];
    ALL_TAC] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[COMPLEX_DIV_1; COMPLEX_POW_1; nome] THEN
  SUBGOAL_THEN
   `(--(Cx(&2) * Cx pi * ii)) pow 2 = --(Cx(&4) * Cx pi pow 2)`
  SUBST1_TAC THENL
   [MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  DISJ_CASES_TAC(REAL_ARITH
   `abs(real_of_int c) = real_of_int c \/
    abs(real_of_int c) = --(real_of_int c)`) THEN
  ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM FAMILY_SUMS_REFLECT_UNIV] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] FAMILY_SUMS_EQ) THEN
  X_GEN_TAC `d:int` THEN DISCH_TAC THEN
  REWRITE_TAC[int_neg_th; CX_NEG] THEN AP_TERM_TAC THEN
  CONV_TAC COMPLEX_RING);;

let EISENSTEIN_E_2_FAMILY_SUMMABLE_LEMMA_1 = prove
 (`!w m k. &0 < m /\ &0 < k /\
           m <= k * norm w /\ m <= &2 * k * norm(w + Cx(&1))
           ==> norm(inv(w pow 2) - (inv w - inv(w + Cx(&1)))) <=
               (&2 * k pow 3) * inv(m pow 3)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `m / k <= norm(w:complex) /\ m / (&2 * k) <= norm(w + Cx(&1))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&0 < k ==> &0 < &2 * k`] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < m / k /\ &0 < m / (&2 * k)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_DIV; REAL_ARITH `&0 < k ==> &0 < &2 * k`];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(w = Cx(&0)) /\ ~(w + Cx(&1) = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM COMPLEX_NORM_NZ] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `inv(w pow 2) - (inv w - inv(w + Cx(&1))) =
    inv(w pow 2 * (w + Cx(&1)))`
  SUBST1_TAC THENL
   [UNDISCH_TAC `~(w + Cx(&1) = Cx(&0))` THEN
    UNDISCH_TAC `~(w = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_NORM_INV; COMPLEX_NORM_MUL; COMPLEX_NORM_POW] THEN
  TRANS_TAC REAL_LE_TRANS `inv((m / k) pow 2 * m / (&2 * k))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LE_INV2; REAL_LT_MUL; REAL_POW_LT; REAL_LE_MUL2;
     REAL_POW_LE2];
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN
    UNDISCH_TAC `&0 < m` THEN UNDISCH_TAC `&0 < k` THEN
    CONV_TAC REAL_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The corrected terms                                                       *)
(*                                                                           *)
(*   (c z + d)^-2 - (1 / (c z + d) - 1 / (c z + d + 1))                      *)
(*                                                                           *)
(* are a summable family over the pairs of integers (c,d), and its sum is    *)
(* (pi^2 / 3) E_2(z).                                                        *)
(* ------------------------------------------------------------------------- *)

let EISENSTEIN_E_2_FAMILY_SUMMABLE = prove
 (`!z. &0 < Im z
       ==> family_summable (:int#int)
            (\(c,d). inv((Cx(real_of_int c) * z + Cx(real_of_int d)) pow 2) -
                     (inv(Cx(real_of_int c) * z + Cx(real_of_int d)) -
                      inv(Cx(real_of_int c) * z +
                          Cx(real_of_int(d + &1)))))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUMMABLE_INT_PAIRS THEN
  ABBREV_TAC `k = (&1 + &2 * norm(z:complex)) / Im z` THEN
  MAP_EVERY EXISTS_TAC [`&2 * k pow 3`; `3`] THEN
  REWRITE_TAC[LE_REFL] THEN
  SUBGOAL_THEN `&1 <= k` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_RDIV_EQ; COMPLEX_NORM_GE_RE_IM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. max (abs x) (abs y) <= k * norm(Cx x * z + Cx y)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN EXPAND_TAC "k" THEN
    ASM_SIMP_TAC[REAL_ARITH `a / b * c:real = (a * c) / b`;
      REAL_LE_RDIV_EQ] THEN
    MP_TAC(SPECL [`z:complex`; `x:real`; `y:real`]
      NORM_LATTICE_POINT_LOWER_BOUND) THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < y ==> abs y = y`] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_CASES_TAC `c:int = &0 /\ d:int = --(&1)` THENL
   [FIRST_X_ASSUM(CONJUNCTS_THEN SUBST_ALL_TAC) THEN
    REWRITE_TAC[int_of_num_th; int_neg_th; int_add_th] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID; CX_NEG; COMPLEX_INV_0;
      COMPLEX_INV_NEG; COMPLEX_POW_NEG; ARITH; COMPLEX_POW_ONE; COMPLEX_INV_1;
      REAL_MUL_RID; COMPLEX_RING `Cx(&1) - (--Cx(&1) - Cx(&0)) = Cx(&2)`;
      COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
    ASM_SMT_TAC[REAL_POW_LE_1];
    ALL_TAC] THEN
  REWRITE_TAC[int_add_th; int_of_num_th; CX_ADD; COMPLEX_ADD_ASSOC] THEN
  ASM_SMT_TAC[EISENSTEIN_E_2_FAMILY_SUMMABLE_LEMMA_1; CX_ADD;
    COMPLEX_ADD_ASSOC]);;

let EISENSTEIN_E_2_FAMILY_SUMS_LEMMA_1 = prove
 (`!z. &0 < Im z
       ==> ((\c. family_sum (:int)
                   (\d. inv((Cx(real_of_int c) * z + Cx(real_of_int d))
                            pow 2)))
            symmetric_sums (Cx(pi pow 2 / &3) * eisenstein_e 2 z)) (:int)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC
   [MATCH_MP FAMILY_SUM_UNIQUE
     (SPEC_ALL(MATCH_MP EISENSTEIN_E_2_INNER_SUMS th))]) THEN
  REWRITE_TAC[SYMMETRIC_SUMS_SERIES_ALT; INT_OF_NUM_EQ; INT_NEG_EQ_0;
    int_of_num_th; int_neg_th; REAL_ABS_NEG; REAL_ABS_NUM; GSYM NOME_POW] THEN
  MP_TAC(SPECL [`1`; `nome (&1) z`] LAMBERT_SERIES_DIVISOR_SUM_POWERS) THEN
  ASM_SIMP_TAC[NORM_NOME_LT_1; REAL_LT_01; COMPLEX_POW_1] THEN
  DISCH_THEN(MP_TAC o SPEC `--(Cx(&8) * Cx pi pow 2)` o
    MATCH_MP SERIES_COMPLEX_LMUL) THEN
  SUBGOAL_THEN
   `Cx(pi pow 2 / &3) * eisenstein_e 2 z - Cx(pi pow 2 / &3) =
    --(Cx(&8) * Cx pi pow 2) *
    infsum (from 1) (\n. Cx(&(divisor_sum 1 n)) * nome (&1) z pow n)`
  SUBST1_TAC THENL
   [REWRITE_TAC[eisenstein_e] THEN
    CONV_TAC(ONCE_DEPTH_CONV BERNOULLI_CONV) THEN
    CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    REWRITE_TAC[CX_DIV; CX_POW] THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUMS_EQ) THEN
  X_GEN_TAC `n:num` THEN REWRITE_TAC[IN_FROM] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[ARITH_RULE `1 <= n ==> ~(n = 0)`] THEN
  CONV_TAC COMPLEX_RING);;

let EISENSTEIN_E_2_FAMILY_SUMS = prove
 (`!z. &0 < Im z
       ==> ((\(c,d). inv((Cx(real_of_int c) * z + Cx(real_of_int d)) pow 2) -
                     (inv(Cx(real_of_int c) * z + Cx(real_of_int d)) -
                      inv(Cx(real_of_int c) * z +
                          Cx(real_of_int(d + &1)))))
            family_sums (Cx(pi pow 2 / &3) * eisenstein_e 2 z)) (:int#int)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP EISENSTEIN_E_2_FAMILY_SUMMABLE) THEN
  REWRITE_TAC[GSYM FAMILY_SUMS_FAMILY_SUM] THEN
  DISCH_THEN(fun th -> MP_TAC th THEN
    MP_TAC(MATCH_MP (REWRITE_RULE[IMP_CONJ] FAMILY_SUMS_FST_SYMMETRIC_SUMS)
     (REWRITE_RULE[GSYM CROSS_UNIV] th))) THEN
  DISCH_THEN(MP_TAC o SPEC
   `\c. family_sum (:int)
         (\d. inv((Cx(real_of_int c) * z + Cx(real_of_int d)) pow 2))`) THEN
  ASM_SMT_TAC[SYMMETRIC_SUMS_INV_POW_2_SHIFT_CORRECTED; CROSS_UNIV;
    FAMILY_SUMS_IMP_SYMMETRIC_SUMS; EISENSTEIN_E_2_FAMILY_SUMS_LEMMA_1;
    SYMMETRIC_SUMS_UNIQUE]);;

(* ------------------------------------------------------------------------- *)
(* The two iterated sums of the terms (c z + d)^-2, and the transformation   *)
(* law of E_2.                                                               *)
(* ------------------------------------------------------------------------- *)

let EISENSTEIN_E_2_ROW_SUMS = prove
 (`!z. &0 < Im z
       ==> ((\c. family_sum (:int)
                   (\d. inv((Cx(real_of_int c) * z + Cx(real_of_int d))
                            pow 2)))
            family_sums (Cx(pi pow 2 / &3) * eisenstein_e 2 z)) (:int)`,
  GEN_TAC THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[GSYM CROSS_UNIV] o
    MATCH_MP EISENSTEIN_E_2_FAMILY_SUMS) THEN
  DISCH_THEN(MATCH_MP_TAC o
    MATCH_MP (REWRITE_RULE[IMP_CONJ] FAMILY_SUMS_FST_SYMMETRIC_SUMS)) THEN
  REWRITE_TAC[SYMMETRIC_SUMS_INV_POW_2_SHIFT_CORRECTED]);;

let EISENSTEIN_E_2_COLUMN_SYMMETRIC_SUMS_LEMMA1 = prove
 (`!z d. &0 < Im z
         ==> ((\c. inv(Cx(real_of_int c) * z + Cx(real_of_int d)))
              symmetric_sums
              (Cx pi / z * ccos(Cx(real_of_int d) * Cx pi / z) /
                           csin(Cx(real_of_int d) * Cx pi / z))) (:int)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `d:int = &0` THENL
   [ASM_SMT_TAC[COMPLEX_MUL_LZERO; CSIN_0; complex_div;
     COMPLEX_INV_0; COMPLEX_MUL_RZERO; COMPLEX_ADD_RID; COMPLEX_VEC_0;
     SYMMETRIC_SUMS_ODD; CX_NEG; COMPLEX_MUL_LNEG; COMPLEX_INV_NEG];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `Cx(real_of_int d) * Cx pi / z = Cx pi * Cx(real_of_int d) / z`
  SUBST1_TAC THENL
   [REWRITE_TAC[complex_div] THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  MATCH_MP_TAC CCOT_PI_SYMMETRIC_SUMS_LINEAR THEN CONJ_TAC THENL
   [ASM_SMT_TAC[IM_CX];
    REWRITE_TAC[CSIN_PI_EQ_0] THEN
    ASM_SMT_TAC[complex_div; IM_MUL_CX; IM_CX; REAL_ENTIRE;
      IM_COMPLEX_INV_EQ_0]]);;

let EISENSTEIN_E_2_COLUMN_SYMMETRIC_SUMS_LEMMA2 = prove
 (`!z. &0 < Im z
       ==> ((\d. family_sum (:int)
                   (\c. inv((Cx(real_of_int c) * z + Cx(real_of_int d))
                            pow 2)) -
                 Cx pi / z *
                 (ccos(Cx(real_of_int d) * Cx pi / z) /
                  csin(Cx(real_of_int d) * Cx pi / z) -
                  ccos(Cx(real_of_int(d + &1)) * Cx pi / z) /
                  csin(Cx(real_of_int(d + &1)) * Cx pi / z)))
            family_sums (Cx(pi pow 2 / &3) * eisenstein_e 2 z)) (:int)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[GSYM CROSS_UNIV] o
    MATCH_MP EISENSTEIN_E_2_FAMILY_SUMS) THEN
  DISCH_THEN(MATCH_MP_TAC o
    MATCH_MP (REWRITE_RULE[IMP_CONJ] FAMILY_SUMS_SND_SYMMETRIC_SUMS)) THEN
  REWRITE_TAC[IN_UNIV] THEN X_GEN_TAC `d:int` THEN
  REWRITE_TAC[COMPLEX_SUB_LDISTRIB] THEN
  MATCH_MP_TAC SYMMETRIC_SUMS_SUB THEN CONJ_TAC THENL
   [ASM_SMT_TAC[FAMILY_SUMS_IMP_SYMMETRIC_SUMS; FAMILY_SUMS_FAMILY_SUM;
     FAMILY_SUMMABLE_INV_POW_LINEAR; IM_CX];
    MATCH_MP_TAC SYMMETRIC_SUMS_SUB THEN
      ASM_SIMP_TAC[EISENSTEIN_E_2_COLUMN_SYMMETRIC_SUMS_LEMMA1]]);;

let EISENSTEIN_E_2_COLUMN_SYMMETRIC_SUMS = prove
 (`!z. &0 < Im z
       ==> ((\d. family_sum (:int)
                   (\c. inv((Cx(real_of_int c) * z + Cx(real_of_int d))
                            pow 2)))
            symmetric_sums
            (Cx(pi pow 2 / &3) * eisenstein_e 2 z -
             Cx(&2) * Cx pi * ii / z)) (:int)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `Im(Cx pi / z) < &0` ASSUME_TAC THENL
   [ASM_SMT_TAC[complex_div; IM_MUL_CX; REAL_LT_MUL; PI_POS; REAL_NEG_GT0;
     IM_COMPLEX_INV_LT_0];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `Cx pi / z` o
    MATCH_MP SYMMETRIC_SUMS_COMPLEX_LMUL o
    MATCH_MP SYMMETRIC_SUMS_CCOT_TELESCOPE) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP FAMILY_SUMS_IMP_SYMMETRIC_SUMS o
    MATCH_MP EISENSTEIN_E_2_COLUMN_SYMMETRIC_SUMS_LEMMA2) THEN
  GEN_REWRITE_TAC I [IMP_IMP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP SYMMETRIC_SUMS_ADD) THEN
  REWRITE_TAC[COMPLEX_RING `(a - b) + b:complex = a`] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[complex_div] THEN CONV_TAC COMPLEX_RING);;

let EISENSTEIN_E_2_INVERSION = prove
 (`!z. &0 < Im z
       ==> eisenstein_e 2 (--inv z) =
           z pow 2 * eisenstein_e 2 z - Cx(&6) * ii * z / Cx pi`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(z = Cx(&0))` ASSUME_TAC THENL
   [ASM_SMT_TAC[IM_CX];
    ALL_TAC] THEN
  MP_TAC(SPEC `--inv z` EISENSTEIN_E_2_ROW_SUMS) THEN
  ASM_REWRITE_TAC[IM_NEG; REAL_NEG_GT0; IM_COMPLEX_INV_LT_0] THEN
  DISCH_THEN(MP_TAC o MATCH_MP FAMILY_SUMS_IMP_SYMMETRIC_SUMS) THEN
  ASM_SIMP_TAC[FAMILY_SUM_INV_POW_LINEAR_INVERSION; LE_REFL] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP EISENSTEIN_E_2_COLUMN_SYMMETRIC_SUMS) THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM SYMMETRIC_SUMS_REFLECT_UNIV] THEN
  DISCH_THEN(MP_TAC o SPEC `z pow 2` o
    MATCH_MP SYMMETRIC_SUMS_COMPLEX_LMUL) THEN
  REWRITE_TAC[] THEN GEN_REWRITE_TAC I [IMP_IMP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP SYMMETRIC_SUMS_UNIQUE) THEN
  REWRITE_TAC[CX_DIV; CX_POW] THEN
  MP_TAC PI_NZ THEN REWRITE_TAC[GSYM CX_INJ] THEN
  UNDISCH_TAC `~(z = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The coefficients of E_4, E_6 and E_8 in closed form.                      *)
(* ------------------------------------------------------------------------- *)

let QCOEFFICIENT_EISENSTEIN_E_4 = prove
 (`!n. qcoefficient (&1) (eisenstein_e 4) n =
       if n = 0 then Cx(&1) else Cx(&240) * Cx(&(divisor_sum 3 n))`,
  REWRITE_TAC[QCOEFFICIENT_EISENSTEIN_E;
              BERNOULLI_CONV `bernoulli 4 (&0)`] THEN
  ASM_SMT_TAC[CX_NEG]);;

let QCOEFFICIENT_EISENSTEIN_E_6 = prove
 (`!n. qcoefficient (&1) (eisenstein_e 6) n =
       if n = 0 then Cx(&1) else --Cx(&504) * Cx(&(divisor_sum 5 n))`,
  REWRITE_TAC[QCOEFFICIENT_EISENSTEIN_E;
              BERNOULLI_CONV `bernoulli 6 (&0)`] THEN
  ASM_SMT_TAC[]);;

let QCOEFFICIENT_EISENSTEIN_E_8 = prove
 (`!n. qcoefficient (&1) (eisenstein_e 8) n =
       if n = 0 then Cx(&1) else Cx(&480) * Cx(&(divisor_sum 7 n))`,
  REWRITE_TAC[QCOEFFICIENT_EISENSTEIN_E;
              BERNOULLI_CONV `bernoulli 8 (&0)`] THEN
  ASM_SMT_TAC[CX_NEG]);;

(* ------------------------------------------------------------------------- *)
(* E_6 vanishes at i.                                                        *)
(* ------------------------------------------------------------------------- *)

let EISENSTEIN_E_6_II = prove
 (`eisenstein_e 6 ii = Cx(&0)`,
  MP_TAC(SPECL [`6`; `ii`] EISENSTEIN_E_INVERSION) THEN
  REWRITE_TAC[IM_II; REAL_LT_01; COMPLEX_INV_II; COMPLEX_NEG_NEG] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  SUBGOAL_THEN `ii pow 6 = --Cx(&1)` SUBST1_TAC THENL
   [REWRITE_TAC[ARITH_RULE `6 = 2 * 3`; GSYM COMPLEX_POW_POW;
                COMPLEX_POW_II_2] THEN
    CONV_TAC COMPLEX_RING;
    CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* The coefficients of E_2 in closed form.                                   *)
(* ------------------------------------------------------------------------- *)

let QCOEFFICIENT_EISENSTEIN_E_2 = prove
 (`!n. qcoefficient (&1) (eisenstein_e 2) n =
       if n = 0 then Cx(&1) else --Cx(&24) * Cx(&(divisor_sum 1 n))`,
  REWRITE_TAC[QCOEFFICIENT_EISENSTEIN_E;
              BERNOULLI_CONV `bernoulli 2 (&0)`] THEN
  ASM_SMT_TAC[]);;
