(* ========================================================================= *)
(* The theta series: its q-series, the inversion formula and the formula at  *)
(* z + 1/2.                                                                  *)
(*                                                                           *)
(*   jacobi_theta z = the sum over all integers n of exp(2 pi i n^2 z),      *)
(*                    that is, 1 + 2 sum_{n >= 1} q^(n^2) with q = nome (&1) *)
(*                    z, defined as the sum of a family over (:int) in the   *)
(*                    sense of Multivariate/family_sums.ml                   *)
(*                                                                           *)
(* The theta series (z is in the upper half-plane, &0 < Im z):               *)
(*   FAMILY_SUMMABLE_JACOBI_THETA, FAMILY_SUMS_JACOBI_THETA: the family is   *)
(*     summable. JACOBI_THETA_SUMS: the series over the natural numbers,     *)
(*     jacobi_theta z = 1 + 2 sum_{n >= 1} q^(n^2).                          *)
(*   JACOBI_THETA_QSERIES: the expansion in nome (&1), with the coefficient  *)
(*     1 at 0, 2 at the squares n^2 >= 1 and 0 elsewhere.                    *)
(*   HOLOMORPHIC_ON_JACOBI_THETA, JACOBI_THETA_PERIODIC (and _TRANSLATION),  *)
(*   LIM_JACOBI_THETA: it is holomorphic on the upper half-plane, has period *)
(*     1 and tends to 1 at +i oo.                                            *)
(*   JACOBI_THETA_INVERSION: jacobi_theta(-1 / (4 z)) =                      *)
(*     csqrt(-2 i z) * jacobi_theta z, with the principal square root (the   *)
(*     real part of -2 i z is positive). JACOBI_THETA_POW_4_INVERSION is the *)
(*     fourth power, without a root.                                         *)
(*   JACOBI_THETA_HALF_SHIFT: jacobi_theta(z + 1/2) =                        *)
(*     2 jacobi_theta(4 z) - jacobi_theta z.                                 *)
(*   Behind the q-series is a general statement: if f(z) is the sum of the   *)
(*   family of the powers nome h z pow (u x), x in s, then the fibres of u   *)
(*   are finite, and f(z) is the sum of the series in nome h with their      *)
(*   cardinalities as coefficients (QSERIES_FAMILY_SUMS_NOME_POW).           *)
(*                                                                           *)
(* Method. The terms are powers of the nome, exp(2 pi i n^2 z) = q^(n^2)     *)
(* (JACOBI_THETA_TERM), so the family is dominated by a geometric series,    *)
(* and grouping it by the exponent gives the q-series, hence holomorphy and  *)
(* the limit at +i oo. On the imaginary axis the inversion formula is        *)
(* THETA_INVERSION of Multivariate/poisson_summation.ml (Poisson summation   *)
(* for the Gaussian); both sides are holomorphic on the upper half-plane, so *)
(* they agree there.                                                         *)
(* ========================================================================= *)
(* Pruned for this repository: 20 of the 58 theorems of this file are kept.  *)

needs "Modular/derivatives.ml";;
needs "Modular/congruence_forms.ml";;

needs "Multivariate/poisson_summation.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Families of powers of the nome. If f(z) is the sum of the family of the   *)
(* powers nome h z pow (u x) over the x in s, then the fibres of u in s are  *)
(* finite, and f(z) is the sum of the series in nome h with their            *)
(* cardinalities as coefficients.                                            *)
(* ------------------------------------------------------------------------- *)

let QSERIES_FAMILY_SUMS_NOME_POW = prove
 (`!h (s:A->bool) u f b.
        (!z. b < Im z ==> ((\x. nome h z pow (u x)) family_sums f z) s)
        ==> (!n. FINITE {x | x IN s /\ u x = n}) /\
            (!z. b < Im z
                 ==> ((\n. Cx(&(CARD {x | x IN s /\ u x = n})) *
                           nome h z pow n) sums f z) (from 0))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `ii * Cx(b + &1)`) THEN
    REWRITE_TAC[IM_MUL_II; RE_CX; REAL_ARITH `b < b + &1`] THEN
    DISCH_THEN(MP_TAC o MATCH_MP FAMILY_SUMS_SUMMABLE) THEN
    DISCH_THEN(MP_TAC o SPEC `norm(nome h (ii * Cx(b + &1)) pow n)` o
      MATCH_MP (REWRITE_RULE[IMP_CONJ] FAMILY_SUMMABLE_FINITE_NORM_GE)) THEN
    REWRITE_TAC[COMPLEX_NORM_NZ; COMPLEX_POW_EQ_0; NOME_NZ] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET) THEN
    ASM_SIMP_TAC[SUBSET; IN_ELIM_THM; REAL_LE_REFL];
    DISCH_TAC] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  REWRITE_TAC[FROM_0] THEN MATCH_MP_TAC FAMILY_SUMS_SERIES THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`u:A->num`; `s:A->bool`; `(:num)`; `\x:A. nome h z pow (u x)`]
   FAMILY_SUMS_PARTITION) THEN
  ASM_SIMP_TAC[IN_UNIV; FAMILY_SUMS_SUMMABLE; FAMILY_SUM_UNIQUE;
    FAMILY_SUM_FINITE; VSUM_CONST; COMPLEX_CMUL]);;

(* ------------------------------------------------------------------------- *)
(* The theta series, as the sum of a family over the integers.               *)
(* ------------------------------------------------------------------------- *)

let jacobi_theta = new_definition
 `jacobi_theta z =
        family_sum (:int)
          (\n. cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int n) pow 2 * z))`;;

let JACOBI_THETA_TERM = prove
 (`!n z. cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int n) pow 2 * z) =
         nome (&1) z pow (num_of_int(abs n) EXP 2)`,
  ASM_SMT_TAC[NOME_POW; nome; COMPLEX_DIV_1; REAL_OF_NUM_POW; CX_POW;
    int_abs_th; REAL_POW2_ABS]);;

let FAMILY_SUMMABLE_JACOBI_THETA = prove
 (`!z. &0 < Im z
       ==> family_summable (:int)
             (\n. cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int n) pow 2 * z))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[JACOBI_THETA_TERM; ISPECL [`f:int->complex`; `0`;
    `0`] FAMILY_SUMMABLE_INT; INT_ABS_NEG; INT_ABS_NUM; NUM_OF_INT_OF_NUM] THEN
  MATCH_MP_TAC SUMMABLE_COMPARISON THEN
  EXISTS_TAC `\k. norm(nome (&1) z) pow k` THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM REAL_SUMMABLE] THEN MATCH_MP_TAC REAL_SUMMABLE_GP THEN
    ASM_SIMP_TAC[REAL_ABS_NORM; NORM_NOME_LT_1; REAL_LT_01];
    EXISTS_TAC `0` THEN X_GEN_TAC `k:num` THEN DISCH_THEN(K ALL_TAC) THEN
    REWRITE_TAC[NORM_LIFT; COMPLEX_NORM_POW; REAL_ABS_POW; REAL_ABS_NORM] THEN
    MATCH_MP_TAC REAL_POW_MONO_INV THEN
    ASM_SIMP_TAC[NORM_POS_LE; REAL_LT_IMP_LE; NORM_NOME_LT_1; REAL_LT_01;
      EXP_2; ARITH_RULE `k <= k * k <=> k * 1 <= k * k`; LE_MULT_LCANCEL] THEN
    ARITH_TAC]);;

let FAMILY_SUMS_JACOBI_THETA = prove
 (`!z. &0 < Im z
       ==> ((\n. cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int n) pow 2 * z))
            family_sums jacobi_theta z) (:int)`,
  REWRITE_TAC[jacobi_theta; FAMILY_SUMS_FAMILY_SUM;
    FAMILY_SUMMABLE_JACOBI_THETA]);;

let JACOBI_THETA_SUMS = prove
 (`!z. &0 < Im z
       ==> ((\n. Cx(&2) * nome (&1) z pow (n EXP 2)) sums
            (jacobi_theta z - Cx(&1))) (from 1)`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP FAMILY_SUMS_INT_SERIES o
    MATCH_MP FAMILY_SUMS_JACOBI_THETA) THEN
  REWRITE_TAC[JACOBI_THETA_TERM; INT_ABS_NEG; INT_ABS_NUM;
              NUM_OF_INT_OF_NUM] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[complex_pow; COMPLEX_RING `x + x = Cx(&2) * x`]);;

(* ------------------------------------------------------------------------- *)
(* The q-series of the theta series.                                         *)
(* ------------------------------------------------------------------------- *)

let JACOBI_THETA_QSERIES = prove
 (`!z. &0 < Im z
       ==> ((\n. (if n = 0 then Cx(&1)
                  else if ?m. n = m EXP 2 then Cx(&2) else Cx(&0)) *
                 nome (&1) z pow n) sums jacobi_theta z) (from 0)`,
  let lemma = prove
   (`!p q. Cx(&(if p then 1 else if q then 2 else 0)) =
           if p then Cx(&1) else if q then Cx(&2) else Cx(&0)`,
    REPEAT GEN_TAC THEN
    MAP_EVERY BOOL_CASES_TAC [`p:bool`; `q:bool`] THEN REWRITE_TAC[]) in
  MP_TAC(ISPECL
   [`&1`; `(:int)`; `\x:int. num_of_int(abs x) EXP 2`; `jacobi_theta`; `&0`]
   QSERIES_FAMILY_SUMS_NOME_POW) THEN
  REWRITE_TAC[GSYM JACOBI_THETA_TERM; FAMILY_SUMS_JACOBI_THETA; IN_UNIV;
    INT_SQUARE_EQ_NUM; CARD_INT_SQUARE_ROOTS; lemma]);;

let HOLOMORPHIC_ON_JACOBI_THETA = prove
 (`jacobi_theta holomorphic_on upper_halfplane`,
  REWRITE_TAC[upper_halfplane] THEN MATCH_MP_TAC QSERIES_IMP_HOLOMORPHIC THEN
  ASM_MESON_TAC[REAL_LT_01; JACOBI_THETA_QSERIES]);;

let JACOBI_THETA_TRANSLATION = prove
 (`!n z. integer n ==> jacobi_theta(z + Cx n) = jacobi_theta z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[jacobi_theta; JACOBI_THETA_TERM] THEN
  MP_TAC(SPECL [`&1`; `z:complex`; `n:real`] NOME_ADD_INTEGER_PERIOD) THEN
  ASM_SIMP_TAC[REAL_MUL_RID]);;

let JACOBI_THETA_PERIODIC = prove
 (`!z. jacobi_theta(z + Cx(&1)) = jacobi_theta z`,
  SIMP_TAC[JACOBI_THETA_TRANSLATION; INTEGER_CLOSED]);;

let LIM_JACOBI_THETA = prove
 (`(jacobi_theta --> Cx(&1)) at_im_posinfinity`,
  MP_TAC(ISPECL
   [`&1`; `jacobi_theta`;
    `\n. if n = 0 then Cx(&1)
         else if ?m. n = m EXP 2 then Cx(&2) else Cx(&0)`; `&0`]
   QSERIES_LIMIT) THEN
  REWRITE_TAC[REAL_LT_01; JACOBI_THETA_QSERIES]);;

(* ------------------------------------------------------------------------- *)
(* The theta series at z / d: a series in nome d, with the same limit.       *)
(* ------------------------------------------------------------------------- *)

let LIM_JACOBI_THETA_DIV = prove
 (`!d. &0 < d ==> ((\z. jacobi_theta(z / Cx d)) --> Cx(&1)) at_im_posinfinity`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`d:real`; `\z. jacobi_theta(z / Cx d)`;
    `\n. if n = 0 then Cx(&1)
         else if ?m. n = m EXP 2 then Cx(&2) else Cx(&0)`; `&0`]
   QSERIES_LIMIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  MP_TAC(SPEC `z / Cx d` JACOBI_THETA_QSERIES) THEN
  ASM_SIMP_TAC[IM_DIV_CX; REAL_LT_DIV; nome; COMPLEX_DIV_1]);;

(* ------------------------------------------------------------------------- *)
(* The inversion formula: on the imaginary axis it is THETA_INVERSION of     *)
(* Multivariate/poisson_summation.ml, and both sides are holomorphic.        *)
(* ------------------------------------------------------------------------- *)

let JACOBI_THETA_IMAGINARY_AXIS = prove
 (`!t. &0 < t
       ==> jacobi_theta(ii * Cx(t / &2)) =
           Cx(&1 +
              &2 * real_infsum (from 1) (\n. exp(--(pi * t * &n pow 2))))`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `ii * Cx(t / &2)` JACOBI_THETA_SUMS) THEN
  ASM_REWRITE_TAC[IM_MUL_II; RE_CX; REAL_HALF] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP THETA_INVERSION) THEN
  REWRITE_TAC[GSYM REAL_SUMS_INFSUM] THEN
  DISCH_THEN(MP_TAC o SPEC `&2` o MATCH_MP REAL_SERIES_LMUL) THEN
  REWRITE_TAC[REAL_SUMS_COMPLEX; o_DEF; IMP_IMP] THEN
  SUBGOAL_THEN
   `!n. Cx(&2) * nome (&1) (ii * Cx(t / &2)) pow (n EXP 2) =
        Cx(&2 * exp(--(pi * t * &n pow 2)))`
   (fun th -> REWRITE_TAC[th])
  THENL
   [ASM_SMT_TAC[NOME_II_CX; CX_POW; CX_MUL; REAL_EXP_N; REAL_OF_NUM_POW];
    DISCH_THEN(MP_TAC o MATCH_MP SERIES_UNIQUE) THEN
    REWRITE_TAC[CX_ADD] THEN CONV_TAC COMPLEX_RING]);;

let JACOBI_THETA_INVERSION_IMAGINARY_AXIS = prove
 (`!t. &0 < t
       ==> jacobi_theta(ii * Cx(inv t / &2)) =
           Cx(sqrt t) * jacobi_theta(ii * Cx(t / &2))`,
  GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[JACOBI_THETA_IMAGINARY_AXIS; REAL_LT_INV_EQ] THEN
  FIRST_ASSUM(SUBST1_TAC o CONJUNCT2 o CONJUNCT2 o
    MATCH_MP THETA_INVERSION) THEN
  REWRITE_TAC[GSYM CX_MUL; REAL_MUL_ASSOC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP REAL_LT_IMP_NZ o
    MATCH_MP SQRT_POS_LT) THEN
  ASM_SIMP_TAC[REAL_MUL_RINV; REAL_MUL_LID] THEN
  REWRITE_TAC[real_div; REAL_MUL_AC]);;

let HOLOMORPHIC_ON_COMPOSE_NEG_INV_UPPER_HALFPLANE = prove
 (`!f c. &0 < c /\ f holomorphic_on upper_halfplane
         ==> (\z. f(--inv(Cx c * z))) holomorphic_on upper_halfplane`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\z. --inv(Cx c * z)`; `f:complex->complex`; `upper_halfplane`;
    `upper_halfplane`] HOLOMORPHIC_ON_COMPOSE_GEN) THEN
  REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[HOLOMORPHIC_ON_NEG; HOLOMORPHIC_ON_INV; HOLOMORPHIC_ON_MUL;
      HOLOMORPHIC_ON_CONST; HOLOMORPHIC_ON_ID; COMPLEX_ENTIRE; CX_INJ;
      REAL_LT_IMP_NZ; UPPER_HALFPLANE_NONZERO];
    ASM_SMT_TAC[IN_UPPER_HALFPLANE; IM_NEG; IM_COMPLEX_INV_LT_0;
      IM_MUL_CX; REAL_LT_MUL]]);;

let HOLOMORPHIC_ON_CSQRT_UPPER_HALFPLANE = prove
 (`!c. &0 < c
       ==> (\z. csqrt(--(Cx c * ii * z))) holomorphic_on upper_halfplane`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\z. --(Cx c * ii * z)`; `csqrt`; `upper_halfplane`;
    `{z | &0 < Re z}`] HOLOMORPHIC_ON_COMPOSE_GEN) THEN
  REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[HOLOMORPHIC_ON_NEG; HOLOMORPHIC_ON_MUL; HOLOMORPHIC_ON_CONST;
    HOLOMORPHIC_ON_ID; HOLOMORPHIC_ON_CSQRT; IN_ELIM_THM; IN_UPPER_HALFPLANE;
    RE_NEG; RE_MUL_CX; RE_MUL_II; REAL_MUL_RNEG; REAL_NEG_NEG; REAL_LT_MUL]);;

let JACOBI_THETA_INVERSION = prove
 (`!z. &0 < Im z
       ==> jacobi_theta(--inv(Cx(&4) * z)) =
           csqrt(--(Cx(&2) * ii * z)) * jacobi_theta z`,
  REWRITE_TAC[GSYM IN_UPPER_HALFPLANE] THEN
  MATCH_MP_TAC ANALYTIC_CONTINUATION_UPPER_HALFPLANE_II_CX THEN
  SIMP_TAC[HOLOMORPHIC_ON_COMPOSE_NEG_INV_UPPER_HALFPLANE;
           HOLOMORPHIC_ON_CSQRT_UPPER_HALFPLANE; HOLOMORPHIC_ON_MUL;
           HOLOMORPHIC_ON_JACOBI_THETA; REAL_OF_NUM_LT; ARITH] THEN
  X_GEN_TAC `s:real` THEN DISCH_TAC THEN
  MP_TAC(SPEC `&2 * s` JACOBI_THETA_INVERSION_IMAGINARY_AXIS) THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < s ==> &0 < &2 * s`;
    REAL_ARITH `(&2 * s) / &2 = s`] THEN
  SUBGOAL_THEN
   `--inv(Cx(&4) * ii * Cx s) = ii * Cx(inv(&2 * s) / &2) /\
    --(Cx(&2) * ii * ii * Cx s) = Cx(&2 * s)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [REWRITE_TAC[CX_DIV; CX_INV; CX_MUL] THEN
    MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_FIELD;
    ASM_SIMP_TAC[CSQRT_CX; REAL_ARITH `&0 < s ==> &0 <= &2 * s`]]);;

(* ------------------------------------------------------------------------- *)
(* The theta series at z + 1/2, from the terms of even and odd index.        *)
(* ------------------------------------------------------------------------- *)

let JACOBI_THETA_TERM_EVEN = prove
 (`!k z. cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int(&2 * k)) pow 2 * z) =
         cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int k) pow 2 * Cx(&4) * z)`,
  REPEAT GEN_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[int_mul_th; int_of_num_th; CX_MUL] THEN
  CONV_TAC COMPLEX_RING);;

let JACOBI_THETA_HALF_SHIFT = prove
 (`!z. &0 < Im z
       ==> jacobi_theta(z + Cx(&1 / &2)) =
           Cx(&2) * jacobi_theta(Cx(&4) * z) - jacobi_theta z`,
  let lemma2 = prove
   (`!n z. cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int n) pow 2 *
                (z + Cx(&1 / &2))) =
           cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int n) pow 2 * z) *
           cexp(Cx pi * ii * Cx(real_of_int n) pow 2)`,
    REPEAT GEN_TAC THEN REWRITE_TAC[GSYM CEXP_ADD] THEN AP_TERM_TAC THEN
    REWRITE_TAC[CX_DIV] THEN CONV_TAC COMPLEX_FIELD)
  and lemma3 = prove
   (`!k. cexp(Cx pi * ii * Cx(real_of_int(&2 * k)) pow 2) = Cx(&1)`,
    GEN_TAC THEN
    SUBGOAL_THEN
     `Cx pi * ii * Cx(real_of_int(&2 * k)) pow 2 =
      Cx(&2 * (&2 * real_of_int k pow 2) * pi) * ii`
    SUBST1_TAC THENL
     [REWRITE_TAC[int_mul_th; int_of_num_th; CX_MUL; CX_POW] THEN
      CONV_TAC COMPLEX_RING;
      ASM_SIMP_TAC[CEXP_INTEGER_2PI; INTEGER_CLOSED; INTEGER_REAL_OF_INT]])
  and lemma4 = prove
   (`!k. cexp(Cx pi * ii * Cx(real_of_int(&2 * k + &1)) pow 2) = --Cx(&1)`,
    GEN_TAC THEN
    SUBGOAL_THEN
     `Cx pi * ii * Cx(real_of_int(&2 * k + &1)) pow 2 =
      Cx(&2 * real_of_int(&2 * k pow 2 + &2 * k) * pi) * ii + ii * Cx pi`
    SUBST1_TAC THENL
     [REWRITE_TAC[int_mul_th; int_add_th; int_pow_th; int_of_num_th;
                  CX_MUL; CX_POW; CX_ADD] THEN
      CONV_TAC COMPLEX_RING;
      SIMP_TAC[CEXP_ADD; CEXP_II_PI; CEXP_INTEGER_2PI;
        INTEGER_REAL_OF_INT] THEN
      CONV_TAC COMPLEX_RING]) in
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(COMPLEX_RING `a + c = Cx(&2) * b ==> a = Cx(&2) * b - c`) THEN
  MATCH_MP_TAC(ISPEC `(:int)` FAMILY_SUMS_UNIQUE) THEN
  EXISTS_TAC
   `\n. cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int n) pow 2 *
             (z + Cx(&1 / &2))) +
        cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int n) pow 2 * z)` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[FAMILY_SUMS_ADD; FAMILY_SUMS_JACOBI_THETA; IM_ADD; IM_CX;
                 REAL_ADD_RID];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) (ISPECL
    [`(:int)`; `IMAGE (\k:int. &2 * k) (:int)`] FAMILY_SUMS_SUPERSET) o
    snd) THEN
  REWRITE_TAC[SUBSET_UNIV; IN_UNIV; IN_IMAGE; COMPLEX_VEC_0] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `n:int` THEN DISCH_TAC THEN
    ABBREV_TAC `k = n div &2` THEN ABBREV_TAC `r = n rem &2` THEN
    SUBGOAL_THEN `r:int = &0 \/ r = &1` (DISJ_CASES_THEN SUBST_ALL_TAC) THENL
     [ASM_INT_ARITH_TAC;
      ASM_SMT_TAC[];
      SUBGOAL_THEN `n:int = &2 * k + &1` SUBST1_TAC THENL
       [ASM_INT_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[lemma2; lemma4] THEN CONV_TAC COMPLEX_RING];
    DISCH_THEN SUBST1_TAC] THEN
  SIMP_TAC[FAMILY_SUMS_REINDEX; INT_ARITH `&2 * x:int = &2 * y <=> x = y`;
    o_DEF; lemma2; lemma3; COMPLEX_MUL_RID; JACOBI_THETA_TERM_EVEN;
    COMPLEX_RING `x + x = Cx(&2) * x`] THEN
  ASM_SMT_TAC[FAMILY_SUMS_COMPLEX_LMUL; FAMILY_SUMS_JACOBI_THETA; IM_MUL_CX]);;

(* ------------------------------------------------------------------------- *)
(* The fourth power of the theta series: the inversion formula without a     *)
(* root.                                                                     *)
(* ------------------------------------------------------------------------- *)

let JACOBI_THETA_POW_4_INVERSION = prove
 (`!z. &0 < Im z
       ==> jacobi_theta(--inv(Cx(&4) * z)) pow 4 =
           --(Cx(&4) * z pow 2) * jacobi_theta z pow 4`,
  SIMP_TAC[JACOBI_THETA_INVERSION] THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `--(Cx(&2) * ii * z)` CSQRT) THEN
  MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_RING);;
