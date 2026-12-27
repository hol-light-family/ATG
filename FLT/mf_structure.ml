(* ========================================================================= *)
(* Level one: structure of the spaces M_k, and identities.                   *)
(*                                                                           *)
(* LEVEL_ONE_WEIGHT_ZERO_CONST: a form of weight 0 is constant. It is        *)
(* MODULAR_FORMS_WEIGHT_ZERO of Modular/level_one.ml, written with the       *)
(* predicate modular_form; likewise the q-expansion lemmas QEXPANSION_SHIFT, *)
(* QEXPANSION_ABSCONV and QEXPANSION_MUL are QSERIES_DIV_NOME_POW,           *)
(* QSERIES_ABSCONV and QSERIES_MUL of Multivariate/periodic_holomorphic.ml   *)
(* on the upper half-plane.                                                  *)
(*                                                                           *)
(* E4^2 = E8 and E4 E6 = E10, where E_k = G_k / (2 zeta(k))                  *)
(* (EISNORM_4_SQUARED and EISNORM_4_6, from EISENSTEIN_E_8_EISENSTEIN_E_4    *)
(* and EISENSTEIN_E_10_EISENSTEIN_E_4_6); comparing coefficients gives the   *)
(* constants 240, 480 and -504. A form in M_k is a cusp form iff its         *)
(* constant coefficient is 0 (MODULAR_FORM_LEVEL_ONE_CUSP), and the quotient *)
(* of a cusp form of weight k >= 12 by Delta is in M_{k-12}                  *)
(* (CUSP_FORM_DIV_DELTA).                                                    *)
(* ========================================================================= *)
(* Pruned for this repository: 46 of the 103 theorems of this file are kept. *)

needs "FLT/mf_level1.ml";;
let mf_structure_saved_interface = !the_interface;;
(* The library's modular invariant j.                                        *)
needs "Modular/klein_j.ml";;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Modular forms of weight 0 for SL2(Z) are constant.                        *)
(* ------------------------------------------------------------------------- *)

let LEVEL_ONE_WEIGHT_ZERO_CONST = prove
 (`!f. modular_form 0 (group_carrier modular_group) f
  ==> ?c. !z. z IN upper_halfplane ==> f z = c`,
  REWRITE_TAC[modular_form; MODULAR_FORMS_WEIGHT_ZERO]);;

(* ------------------------------------------------------------------------- *)
(* Shifting q-expansions: order of vanishing at infinity.                    *)
(* ------------------------------------------------------------------------- *)

let QEXPANSION_SHIFT = prove
 (`!h f a m.
        &0 < h /\
        (!z. z IN upper_halfplane
         ==> ((\n. a n * nome h z pow n) sums f z) (from 0)) /\
        (!n. n < m ==> a n = Cx(&0))
        ==> !z. z IN upper_halfplane
                ==> ((\n. a(n + m) * nome h z pow n) sums
                     (f z / nome h z pow m)) (from 0)`,
  REWRITE_TAC[IN_UPPER_HALFPLANE] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC QSERIES_DIV_NOME_POW THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Closure properties of spaces of modular forms.                            *)
(* ------------------------------------------------------------------------- *)

let CUSP_FORM_IMP_MODULAR_FORM = prove
 (`!k G f. cusp_form k G f ==> modular_form k G f`,
  SIMP_TAC[CUSP_FORM_ALT; MODULAR_FORM_ALT;
           CUSP_FORM_MULT_IMP_MODULAR_FORM_MULT]);;

let MODULAR_FORM_CMUL = prove
 (`!k G c f. modular_form k G f ==> modular_form k G (\z. c * f z)`,
  SIMP_TAC[MODULAR_FORM_ALT; MODULAR_FORM_MULT_CMUL]);;

let MODULAR_FORM_SUB = prove
 (`!k G f g. modular_form k G f /\ modular_form k G g
             ==> modular_form k G (\z. f z - g z)`,
  REWRITE_TAC[modular_form; MODULAR_FORMS_SUB]);;

let MODULAR_FORM_PRODUCT = prove
 (`!k l G f g. modular_form k G f /\ modular_form l G g
               ==> modular_form (k + l) G (\z. f z * g z)`,
  REWRITE_TAC[MODULAR_FORM_ALT] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num`; `l:num`; `G:mat2->bool`; `\A:mat2. Cx(&1)`;
                 `\A:mat2. Cx(&1)`; `f:complex->complex`;
                 `g:complex->complex`] MODULAR_FORM_MULT_PRODUCT) THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_LID]);;

let MODULAR_FORM_CONST = prove
 (`!G c. modular_form 0 G (\z. c)`,
  REWRITE_TAC[MODULAR_FORM; MODULAR_SLASH_NUM; complex_pow; COMPLEX_INV_1;
              COMPLEX_MUL_LID; HOLOMORPHIC_ON_CONST;
              BOUNDED_AT_INFINITY_CONST]);;

let MODULAR_FORM_POW = prove
 (`!k G f n. modular_form k G f ==> modular_form (n * k) G (\z. f z pow n)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THEN
  REWRITE_TAC[MULT_CLAUSES; complex_pow; MODULAR_FORM_CONST] THEN
  ASM_SMT_TAC[MODULAR_FORM_PRODUCT]);;

let MODULAR_FORM_MULT_EQ = prove
 (`!k G m f g.
        G SUBSET group_carrier modular_group /\
            (!z. z IN upper_halfplane ==> f z = g z)
        ==> (modular_form_mult k G m f <=> modular_form_mult k G m g)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!A z. A IN group_carrier modular_group /\ z IN upper_halfplane
       ==> modular_slash (&k) A f z = modular_slash (&k) A g z`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[SLASH_APPLY; FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE;
      MODULAR_GROUP_CARRIER; IN_ELIM_THM; INT_LT_01];
    ALL_TAC] THEN
  ASM_SMT_TAC[modular_form_mult; HOLOMORPHIC_TRANSFORM; BOUNDED_AT_INFINITY_EQ]);;

let MODULAR_FORM_EQ = prove
 (`!k G f g. G SUBSET group_carrier modular_group /\
  (!z. z IN upper_halfplane ==> f z = g z)
             ==> (modular_form k G f <=> modular_form k G g)`,
  ASM_SMT_TAC[MODULAR_FORM_ALT; MODULAR_FORM_MULT_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Linearity and products of q-expansions.                                   *)
(* ------------------------------------------------------------------------- *)

let QCOEFF_SUB = prove
 (`!h f g a b.
        &0 < h /\
        (!z. z IN upper_halfplane
         ==> ((\n. a n * nome h z pow n) sums f z) (from 0)) /\
        (!z. z IN upper_halfplane
         ==> ((\n. b n * nome h z pow n) sums g z) (from 0))
        ==> qcoefficient h (\z. f z - g z) = \n. a n - b n`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC QCOEFF_UNIQUE THEN
  ASM_SIMP_TAC[COMPLEX_SUB_RDISTRIB; SERIES_SUB]);;

let QCOEFF_CMUL = prove
 (`!h f a c.
        &0 < h /\
        (!z. z IN upper_halfplane
         ==> ((\n. a n * nome h z pow n) sums f z) (from 0))
        ==> qcoefficient h (\z. c * f z) = \n. c * a n`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC QCOEFF_UNIQUE THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN
  MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN ASM_SIMP_TAC[]);;

let QEXPANSION_ABSCONV = prove
 (`!h f a z.
        &0 < h /\
        (!z. z IN upper_halfplane
         ==> ((\n. a n * nome h z pow n) sums f z) (from 0)) /\
        z IN upper_halfplane
        ==> summable (from 0) (\n. lift(norm(a n * nome h z pow n)))`,
  REWRITE_TAC[IN_UPPER_HALFPLANE; QSERIES_ABSCONV]);;

let QEXPANSION_MUL = prove
 (`!h f g a b.
        &0 < h /\
        (!z. z IN upper_halfplane
         ==> ((\n. a n * nome h z pow n) sums f z) (from 0)) /\
        (!z. z IN upper_halfplane
         ==> ((\n. b n * nome h z pow n) sums g z) (from 0))
        ==> !z. z IN upper_halfplane
                ==> ((\n. vsum(0..n) (\i. a i * b(n - i)) * nome h z pow n)
                     sums (f z * g z)) (from 0)`,
  REWRITE_TAC[IN_UPPER_HALFPLANE] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC QSERIES_MUL THEN ASM_REWRITE_TAC[]);;

let QCOEFF_MUL = prove
 (`!h f g a b.
        &0 < h /\
        (!z. z IN upper_halfplane
         ==> ((\n. a n * nome h z pow n) sums f z) (from 0)) /\
        (!z. z IN upper_halfplane
         ==> ((\n. b n * nome h z pow n) sums g z) (from 0))
        ==> qcoefficient h (\z. f z * g z) =
            \n. vsum(0..n) (\i. a i * b(n - i))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC QCOEFF_UNIQUE THEN
  ASM_SIMP_TAC[QEXPANSION_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The same for level one forms, with their own coefficients.                *)
(* ------------------------------------------------------------------------- *)

let QCOEFF_LEVEL_ONE_SUB = prove
 (`!k f g. modular_form k (group_carrier modular_group) f /\
  modular_form k (group_carrier modular_group) g
           ==> qcoefficient (&1) (\z. f z - g z) =
               \n. qcoefficient (&1) f n - qcoefficient (&1) g n`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC QCOEFF_SUB THEN
  ASM_SMT_TAC[MODULAR_FORM_LEVEL_ONE_QEXPANSION]);;

let QCOEFF_LEVEL_ONE_CMUL = prove
 (`!k c f. modular_form k (group_carrier modular_group) f
           ==> qcoefficient (&1) (\z. c * f z) =
               \n. c * qcoefficient (&1) f n`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC QCOEFF_CMUL THEN
  ASM_SIMP_TAC[REAL_LT_01; MODULAR_FORM_LEVEL_ONE_QEXPANSION]);;

let QCOEFF_LEVEL_ONE_MUL = prove
 (`!k l f g. modular_form k (group_carrier modular_group) f /\
  modular_form l (group_carrier modular_group) g
             ==> qcoefficient (&1) (\z. f z * g z) =
                 \n. vsum(0..n)
                     (\i. qcoefficient (&1) f i *
                      qcoefficient (&1) g (n - i))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC QCOEFF_MUL THEN
  ASM_SMT_TAC[MODULAR_FORM_LEVEL_ONE_QEXPANSION]);;

let QCOEFF_DELTA = prove
 (`qcoefficient (&1) modular_discriminant =
   \n. higher_complex_derivative n deltag (Cx(&0)) / Cx(&(FACT n))`,
  MATCH_MP_TAC QCOEFF_UNIQUE THEN REWRITE_TAC[REAL_LT_01; DELTA_QEXPANSION]);;

let QCOEFF_DELTA_0_1 = prove
 (`qcoefficient (&1) modular_discriminant 0 = Cx(&0) /\
  qcoefficient (&1) modular_discriminant 1 = Cx(&1)`,
  ASM_SMT_TAC[QCOEFF_DELTA; DELTA_COEFF_1; higher_complex_derivative;
    COMPLEX_DIV_1; deltag; COMPLEX_MUL_LZERO]);;

(* ------------------------------------------------------------------------- *)
(* Consequences of the Sturm bound at level one.                             *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORM_LEVEL_ONE_CUSP = prove
 (`!k f. modular_form k (group_carrier modular_group) f
         ==>
         (cusp_form k (group_carrier modular_group) f
          <=> qcoefficient (&1) f 0 = Cx(&0))`,
  ASM_SMT_TAC[MODULAR_FORM_LEVEL_ONE_QEXPANSION; QEXPANSION_VANISHING;
    REAL_LT_01; MODULAR_FORM_LEVEL_ONE; CUSP_FORM_LEVEL_ONE]);;

let CUSP_FORM_DIV_DELTA = prove
 (`!k f. cusp_form k (group_carrier modular_group) f /\ 12 <= k
         ==> modular_form (k - 12) (group_carrier modular_group)
             (\z. f z / modular_discriminant z)`,
  REWRITE_TAC[modular_form; cusp_form; CUSP_FORMS_LEVEL_ONE_DISCRIMINANT] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `g:complex->complex` STRIP_ASSUME_TAC) ASSUME_TAC) THEN
  ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB] THEN
  MATCH_MP_TAC MODULAR_FORMS_EQ THEN EXISTS_TAC `g:complex->complex` THEN
  ASM_SIMP_TAC[SUBSET_REFL] THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL MODULAR_DISCRIMINANT_NONZERO) THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* Normalized Eisenstein series E_k = G_k / (2 zeta(k)).                     *)
(* ------------------------------------------------------------------------- *)

let ZETAK_GE_1 = prove
 (`!k. 2 <= k ==> &1 <= zetak k`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ZETAK_SUMS) THEN
  MP_TAC(ISPECL [`\n. inv(&n pow k)`; `from 0`; `{1}`]
    REAL_PARTIAL_SUMS_LE_INFSUM_GEN) THEN
  ASM_SMT_TAC[FINITE_SING; SING_SUBSET; IN_FROM; LE_0; SUM_SING; REAL_POW_ONE;
    REAL_INV_1; REAL_LE_INV_EQ; REAL_POW_LE; REAL_POS; real_summable;
    REAL_INFSUM_UNIQUE]);;

let EISENSTEIN_E_EISENSTEIN_G = prove
 (`!k z. EVEN k /\ 4 <= k /\ z IN upper_halfplane
         ==> eisenstein_e k z = eisenstein_g k z / Cx(&2 * zetak k)`,
  REWRITE_TAC[IN_UPPER_HALFPLANE] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[EISENSTEIN_G_EISENSTEIN_E] THEN
  MP_TAC(SPEC `k:num` RIEMANN_ZETA_NUM_NONZERO) THEN
  ASM_SIMP_TAC[RIEMANN_ZETA_NUM_ZETAK; ARITH_RULE `4 <= k ==> 2 <= k`;
    CX_MUL] THEN CONV_TAC COMPLEX_FIELD);;

let eisconst = new_definition
 `eisconst k = (--(Cx(&2) * Cx pi * ii)) pow k /
               (Cx(&(FACT(k - 1))) * Cx(zetak k))`;;

let eisncoeff = new_definition
 `eisncoeff k n = if n = 0 then Cx(&1)
                  else eisconst k * Cx(&(divisor_sum (k - 1) n))`;;

let EISNORM_QEXPANSION = prove
 (`!k z. 4 <= k /\ EVEN k /\ z IN upper_halfplane
         ==> ((\n. eisncoeff k n * nome (&1) z pow n) sums eisenstein_e k z)
             (from 0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(Cx(zetak k) = Cx(&0))` ASSUME_TAC THENL
   [ASM_SMT_TAC[CX_INJ; ZETAK_GE_1];
    ALL_TAC] THEN
  ASM_SIMP_TAC[EISENSTEIN_E_EISENSTEIN_G] THEN
  SUBGOAL_THEN
   `!n. eisncoeff k n * nome (&1) z pow n =
        (eiscoeff k n * nome (&1) z pow n) / Cx(&2 * zetak k)`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN REWRITE_TAC[eisncoeff; eiscoeff; eisconst] THEN
    SUBGOAL_THEN `~(Cx(&(FACT(k - 1))) = Cx(&0))` MP_TAC THENL
     [REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; FACT_NZ]; ALL_TAC] THEN
    UNDISCH_TAC `~(Cx(zetak k) = Cx(&0))` THEN
    COND_CASES_TAC THEN REWRITE_TAC[CX_MUL] THEN CONV_TAC COMPLEX_FIELD;
    ASM_SIMP_TAC[SERIES_COMPLEX_DIV; EISENSTEIN_QEXPANSION]]);;

let QCOEFF_EISNORM = prove
 (`!k. 4 <= k /\ EVEN k ==> qcoefficient (&1) (eisenstein_e k) = eisncoeff k`,
  ASM_SMT_TAC[QCOEFF_UNIQUE; EISNORM_QEXPANSION]);;

let EISNORM_MODULAR_FORM = prove
 (`!k. 4 <= k /\ EVEN k
  ==> modular_form k (group_carrier modular_group) (eisenstein_e k)`,
  SIMP_TAC[modular_form; EISENSTEIN_E_MODULAR_FORM]);;

(* ------------------------------------------------------------------------- *)
(* Small computations: divisor sums at 1 and 2, short sums.                  *)
(* ------------------------------------------------------------------------- *)

let DIVIDES_TWO_CASES = prove
 (`!d. d divides 2 <=> d = 1 \/ d = 2`,
  ASM_SMT_TAC[DIVIDES_LE_STRONG; divides]);;

let DSIGMA_2 = prove
 (`!k. divisor_sum k 2 = 1 + 2 EXP k`,
  GEN_TAC THEN SIMP_TAC[divisor_sum; DIVIDES_TWO_CASES;
    SET_RULE `{d:A | d = a \/ d = b} = {a,b}`; NSUM_CLAUSES; FINITE_INSERT;
    FINITE_EMPTY; IN_INSERT; NOT_IN_EMPTY; ARITH_EQ; EXP_ONE; ADD_CLAUSES]);;

let VSUM_NUMSEG_012 = prove
 (`!f:num->real^N.
        vsum(0..0) f = f 0 /\ vsum(0..1) f = f 0 + f 1 /\
        vsum(0..2) f = f 0 + f 1 + f 2`,
  ASM_SMT_TAC[VSUM_CLAUSES_NUMSEG; VECTOR_ADD_AC]);;

let EISNCOEFF_0 = prove
 (`!k. eisncoeff k 0 = Cx(&1)`,
  REWRITE_TAC[eisncoeff]);;

let EISNCOEFF_1 = prove
 (`!k. eisncoeff k 1 = eisconst k`,
  REWRITE_TAC[eisncoeff; ARITH_EQ; DIVISOR_SUM_1; COMPLEX_MUL_RID]);;

let EISNCOEFF_2 = prove
 (`!k. eisncoeff k 2 = eisconst k * Cx(&(1 + 2 EXP (k - 1)))`,
  REWRITE_TAC[eisncoeff; ARITH_EQ; DSIGMA_2]);;

let EISCONST_NZ = prove
 (`!k. 2 <= k ==> ~(eisconst k = Cx(&0))`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[eisconst; complex_div; COMPLEX_ENTIRE; COMPLEX_INV_EQ_0;
              COMPLEX_POW_EQ_0; COMPLEX_NEG_EQ_0; CX_INJ; REAL_OF_NUM_EQ;
              FACT_NZ; II_NZ; PI_NZ; ARITH_EQ] THEN
  ASM_SMT_TAC[ZETAK_GE_1]);;

(* ------------------------------------------------------------------------- *)
(* Coefficients of products of normalized Eisenstein series.                 *)
(* ------------------------------------------------------------------------- *)

let QCOEFF_EISNORM_MUL = prove
 (`!a b n. 4 <= a /\ EVEN a /\ 4 <= b /\ EVEN b
           ==> qcoefficient (&1) (\z. eisenstein_e a z * eisenstein_e b z) n =
               vsum(0..n) (\i. eisncoeff a i * eisncoeff b (n - i))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`a:num`; `b:num`; `eisenstein_e a`; `eisenstein_e b`]
    QCOEFF_LEVEL_ONE_MUL) THEN
  ASM_SIMP_TAC[EISNORM_MODULAR_FORM; QCOEFF_EISNORM]);;

(* ------------------------------------------------------------------------- *)
(* E4^2 = E8, hence c_4 = 240 and c_8 = 480.                                 *)
(* ------------------------------------------------------------------------- *)

let EISNORM_4_SQUARED = prove
 (`!z. z IN upper_halfplane ==> eisenstein_e 4 z pow 2 = eisenstein_e 8 z`,
  SIMP_TAC[EISENSTEIN_E_8_EISENSTEIN_E_4]);;

let EISNORM_4_8_COEFFS = prove
 (`!n. vsum(0..n) (\i. eisncoeff 4 i * eisncoeff 4 (n - i)) = eisncoeff 8 n`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `qcoefficient (&1) (\z. eisenstein_e 4 z * eisenstein_e 4 z) =
       qcoefficient (&1) (eisenstein_e 8)`
  MP_TAC THENL
   [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
    REWRITE_TAC[GSYM COMPLEX_POW_2; EISNORM_4_SQUARED];
    DISCH_THEN(MP_TAC o C AP_THM `n:num`) THEN
    SIMP_TAC[QCOEFF_EISNORM_MUL; QCOEFF_EISNORM; ARITH]]);;

let EISCONST_4 = prove
 (`eisconst 4 = Cx(&240)`,
  MP_TAC(SPEC `1` EISNORM_4_8_COEFFS) THEN
  MP_TAC(SPEC `2` EISNORM_4_8_COEFFS) THEN
  REWRITE_TAC[VSUM_NUMSEG_012] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[EISNCOEFF_0; EISNCOEFF_1; EISNCOEFF_2] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  MP_TAC(SPEC `4` EISCONST_NZ) THEN REWRITE_TAC[ARITH] THEN
  CONV_TAC COMPLEX_FIELD);;

let EISCONST_8 = prove
 (`eisconst 8 = Cx(&480)`,
  MP_TAC(SPEC `1` EISNORM_4_8_COEFFS) THEN
  REWRITE_TAC[VSUM_NUMSEG_012] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[EISNCOEFF_0; EISNCOEFF_1; EISCONST_4] THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* E4 E6 = E10, hence c_6 = -504.                                            *)
(* ------------------------------------------------------------------------- *)

let EISNORM_4_6 = prove
 (`!z. z IN upper_halfplane
  ==> eisenstein_e 4 z * eisenstein_e 6 z = eisenstein_e 10 z`,
  SIMP_TAC[EISENSTEIN_E_10_EISENSTEIN_E_4_6]);;

let EISNORM_4_6_COEFFS = prove
 (`!n. vsum(0..n) (\i. eisncoeff 4 i * eisncoeff 6 (n - i)) = eisncoeff 10 n`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `qcoefficient (&1) (\z. eisenstein_e 4 z * eisenstein_e 6 z) =
       qcoefficient (&1) (eisenstein_e 10)`
  MP_TAC THENL
   [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
    REWRITE_TAC[EISNORM_4_6];
    DISCH_THEN(MP_TAC o C AP_THM `n:num`) THEN
    SIMP_TAC[QCOEFF_EISNORM_MUL; QCOEFF_EISNORM; ARITH]]);;

let EISCONST_6 = prove
 (`eisconst 6 = --Cx(&504)`,
  MP_TAC(SPEC `1` EISNORM_4_6_COEFFS) THEN
  MP_TAC(SPEC `2` EISNORM_4_6_COEFFS) THEN
  REWRITE_TAC[VSUM_NUMSEG_012] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[EISNCOEFF_0; EISNCOEFF_1; EISNCOEFF_2; EISCONST_4] THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The coefficients of E4 and E8 through sigma_3 and sigma_7.                *)
(* ------------------------------------------------------------------------- *)

let EISNCOEFF_4_8 = prove
 (`(!n. eisncoeff 4 n =
        if n = 0 then Cx(&1) else Cx(&240 * &(divisor_sum 3 n))) /\
   (!n. eisncoeff 8 n =
        if n = 0 then Cx(&1) else Cx(&480 * &(divisor_sum 7 n)))`,
  ASM_SMT_TAC[eisncoeff; EISCONST_4; EISCONST_8; CX_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The q-coefficients of a constant function.                                *)
(* ------------------------------------------------------------------------- *)

let QCOEFF_CONST = prove
 (`!h c. &0 < h ==> qcoefficient h (\z. c) = \n. if n = 0 then c else Cx(&0)`,
  SIMP_TAC[FUN_EQ_THM; QCOEFFICIENT_CONST]);;

the_interface := mf_structure_saved_interface;;
