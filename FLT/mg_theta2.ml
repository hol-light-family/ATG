(* ========================================================================= *)
(* The Jacobi theta function of two variables and its functional equation.   *)
(*                                                                           *)
(*   jacobi_theta2 z t = the sum over all integers n of                      *)
(*                       exp(2 pi i n z + pi i n^2 t)                        *)
(*                                                                           *)
(* , the sum of a family over (:int) in the sense of                         *)
(* Multivariate/family_sums.ml, as jacobi_theta of Modular/theta.ml is.      *)
(*                                                                           *)
(* Main theorems:                                                            *)
(*   FAMILY_SUMS_JACOBI_THETA2   the family has the sum jacobi_theta2 z t    *)
(*                               when Im t > 0                               *)
(*   HOLOMORPHIC_ON_JACOBI_THETA2_COMPOSE                                    *)
(*                               w |-> jacobi_theta2 (f w) (g w) is          *)
(*                               holomorphic for holomorphic f, g with       *)
(*                               Im(g w) > 0                                 *)
(*   JACOBI_THETA2_NEG           evenness in z                               *)
(*   JACOBI_THETA2_FUNCTIONAL_EQUATION                                       *)
(*                               the transformation under t |-> -1/t: from   *)
(*                               THETA_INVERSION_EVEN                        *)
(*                               (Multivariate/poisson_summation.ml) for     *)
(*                               real z and t on the imaginary axis, by      *)
(*                               analytic continuation in z and then in t    *)
(*                                                                           *)
(* Loading: the order of the needs lines and the calls of prioritize         *)
(* between them are chosen so that in a fresh load every file is read under  *)
(* the order of the numeral priorities that a fresh load of the first of     *)
(* these lines that reads it gives it. type_invention_error is off for the   *)
(* needs lines and on for the text, which is read with the complex numbers   *)
(* first; the interface and the flag are restored at the end.                *)
(* ========================================================================= *)
(* Pruned for this repository: 18 of the 54 theorems of this file are kept.  *)

let mg_theta2_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "Multivariate/poisson_summation.ml";;
type_invention_error := false;;
needs "Multivariate/family_sums.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "Multivariate/qseries.ml";;
type_invention_error := true;;

let mg_theta2_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The definition, the norm of a term and a summable majorant.               *)
(* ------------------------------------------------------------------------- *)

let jacobi_theta2 = new_definition
 `jacobi_theta2 z t =
    family_sum (:int)
      (\n. cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int n) * z +
                Cx pi * ii * Cx(real_of_int n) pow 2 * t))`;;

let NORM_JACOBI_THETA2_TERM = prove
 (`!n z t. norm(cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int n) * z +
                     Cx pi * ii * Cx(real_of_int n) pow 2 * t)) =
           exp(--(&2 * pi * real_of_int n * Im z +
                  pi * real_of_int n pow 2 * Im t))`,
  ASM_SMT_TAC[NORM_CEXP; RE_ADD; CX_POW; RE_MUL_CX; RE_MUL_II; IM_MUL_CX]);;

let FAMILY_SUMMABLE_GAUSSIAN_MAJORANT = prove
 (`!Bv c. &0 < c
         ==> family_summable (:int)
               (\n. lift(exp(&2 * pi * Bv * abs(real_of_int n) -
                             pi * c * real_of_int n pow 2)))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ISPECL [`f:int->real^1`; `0`; `0`] FAMILY_SUMMABLE_INT;
    NORM_LIFT; REAL_ABS_EXP; int_neg_th; int_of_num_th; REAL_ABS_NEG;
    REAL_ABS_NUM; REAL_POW_NEG; ARITH] THEN
  SUBGOAL_THEN
   `real_summable (from 0) (\k. exp(&2 * pi * Bv * &k - pi * c * &k pow 2))`
  MP_TAC THENL
   [ALL_TAC; SIMP_TAC[REAL_SUMMABLE; o_DEF]] THEN
  MATCH_MP_TAC REAL_SUMMABLE_COMPARISON THEN
  EXISTS_TAC `\k. exp(-- &1) pow k` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_SUMMABLE_GP; REAL_ABS_EXP; REAL_EXP_MONO_LT; REAL_EXP_0];
    ALL_TAC] THEN
  MP_TAC(SPEC `(&2 * pi * Bv + &1) / (pi * c)` REAL_ARCH_SIMPLE) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_LT_MUL; PI_POS] THEN DISCH_TAC THEN
  X_GEN_TAC `n:num` THEN REWRITE_TAC[GE; IN_FROM] THEN STRIP_TAC THEN
  REWRITE_TAC[REAL_ABS_EXP; GSYM REAL_EXP_N; REAL_EXP_MONO_LE] THEN
  MATCH_MP_TAC(REAL_ARITH
   `&0 <= n * ((pi * c) * n - (&2 * pi * Bv + &1))
    ==> &2 * pi * Bv * n - pi * c * n pow 2 <= n * -- &1`) THEN
  ASM_SMT_TAC[REAL_LE_MUL; REAL_SUB_LE; REAL_LE_TRANS; REAL_MUL_SYM;
    REAL_LE_RMUL; PI_POS]);;

let JACOBI_THETA2_TERM_BOUND = prove
 (`!n z t Bv c.
        abs(Im z) <= Bv /\ c <= Im t
        ==> norm(cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int n) * z +
                      Cx pi * ii * Cx(real_of_int n) pow 2 * t)) <=
            exp(&2 * pi * Bv * abs(real_of_int n) -
                pi * c * real_of_int n pow 2)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[NORM_JACOBI_THETA2_TERM; REAL_EXP_MONO_LE] THEN
  MATCH_MP_TAC(REAL_ARITH
   `&0 <= pi * (&2 * (b0 + a) + (r - p))
    ==> --(&2 * pi * a + pi * r) <= &2 * pi * b0 - pi * p`) THEN
  MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[PI_POS_LE] THEN
  MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `abs(a) <= b0 ==> &0 <= &2 * (b0 + a)`) THEN
    ASM_SMT_TAC[REAL_ABS_MUL; REAL_LE_LMUL];
    REWRITE_TAC[REAL_ARITH `(x:real) * t - c * x = x * (t - c)`] THEN
    ASM_SMT_TAC[REAL_LE_MUL; REAL_LE_POW_2]]);;

let FAMILY_SUMMABLE_JACOBI_THETA2 = prove
 (`!z t. &0 < Im t
         ==> family_summable (:int)
              (\n. cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int n) * z +
                        Cx pi * ii * Cx(real_of_int n) pow 2 * t))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUMMABLE_COMPARISON THEN
  EXISTS_TAC `\n. exp(&2 * pi * abs(Im z) * abs(real_of_int n) -
                      pi * Im t * real_of_int n pow 2)` THEN
  ASM_SIMP_TAC[FAMILY_SUMMABLE_GAUSSIAN_MAJORANT; JACOBI_THETA2_TERM_BOUND;
               REAL_LE_REFL]);;

let FAMILY_SUMS_JACOBI_THETA2 = prove
 (`!z t. &0 < Im t
         ==> ((\n. cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int n) * z +
                        Cx pi * ii * Cx(real_of_int n) pow 2 * t))
              family_sums jacobi_theta2 z t) (:int)`,
  REWRITE_TAC[jacobi_theta2; FAMILY_SUMS_FAMILY_SUM;
    FAMILY_SUMMABLE_JACOBI_THETA2]);;

let HOLOMORPHIC_ON_CEXP_COMPOSE = prove
 (`!f s. f holomorphic_on s ==> (\w. cexp(f w)) holomorphic_on s`,
  ASM_SMT_TAC[o_DEF; HOLOMORPHIC_ON_COMPOSE; HOLOMORPHIC_ON_CEXP]);;

(* Holomorphy of expressions built from constants, the variable, +, -, *,   *)
(* negation, powers and cexp (and functions known to be holomorphic).        *)

let HOLOMORPHIC_ARITH_TAC =
  REPEAT(FIRST
   [MATCH_ACCEPT_TAC HOLOMORPHIC_ON_CONST;
    MATCH_ACCEPT_TAC HOLOMORPHIC_ON_ID;
    MATCH_MP_TAC HOLOMORPHIC_ON_ADD THEN CONJ_TAC;
    MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN CONJ_TAC;
    MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN CONJ_TAC;
    MATCH_MP_TAC HOLOMORPHIC_ON_NEG;
    MATCH_MP_TAC HOLOMORPHIC_ON_POW;
    MATCH_MP_TAC HOLOMORPHIC_ON_CEXP_COMPOSE]) THEN
  ASM_REWRITE_TAC[ETA_AX];;

(* ------------------------------------------------------------------------- *)
(* Holomorphy along holomorphic curves (w |-> (f w, g w)) with Im(g w) > 0:  *)
(* the symmetric partial sums converge uniformly near each point.            *)
(* ------------------------------------------------------------------------- *)

let HOLOMORPHIC_ON_JACOBI_THETA2_COMPOSE = prove
 (`!f gf s. open s /\ f holomorphic_on s /\ gf holomorphic_on s /\
           (!w. w IN s ==> &0 < Im(gf w))
           ==> (\w. jacobi_theta2 (f w) (gf w)) holomorphic_on s`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HOLOMORPHIC_UNIFORM_SEQUENCE THEN
  EXISTS_TAC
   `\k w. vsum {n:int | -- &k <= n /\ n <= &k}
            (\n. cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int n) *
                      (f:complex->complex) w +
                      Cx pi * ii * Cx(real_of_int n) pow 2 *
                      (gf:complex->complex) w))` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `k:num` THEN MATCH_MP_TAC HOLOMORPHIC_ON_VSUM THEN
    REWRITE_TAC[FINITE_INT_SEG] THEN X_GEN_TAC `n:int` THEN DISCH_TAC THEN
    HOLOMORPHIC_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `x:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(f:complex->complex) continuous (at x) /\
                (gf:complex->complex) continuous (at x)`
  MP_TAC THENL
   [ASM_MESON_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_AT;
                  HOLOMORPHIC_ON_IMP_CONTINUOUS_ON];
    ALL_TAC] THEN
  REWRITE_TAC[continuous_at] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o SPEC `&1`)
   (MP_TAC o SPEC `Im((gf:complex->complex) x) / &2`)) THEN
  ASM_SIMP_TAC[REAL_LT_01; REAL_HALF] THEN
  DISCH_THEN(X_CHOOSE_THEN `dg:real` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `df:real` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o SPEC `x:complex` o
    GEN_REWRITE_RULE I [OPEN_CONTAINS_CBALL]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d0:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `min d0 (min (df / &2) (dg / &2))` THEN
  ASM_REWRITE_TAC[REAL_LT_MIN; REAL_HALF] THEN CONJ_TAC THENL
   [TRANS_TAC SUBSET_TRANS `cball(x:complex,d0)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SUBSET_CBALL THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`(:int)`;
    `\w n. cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int n) *
                (f:complex->complex) w +
                Cx pi * ii * Cx(real_of_int n) pow 2 * gf w)`;
    `\n. exp(&2 * pi * (norm((f:complex->complex) x) + &1) *
             abs(real_of_int n) -
             pi * (Im((gf:complex->complex) x) / &2) *
             real_of_int n pow 2)`;
    `e:real`] FAMILY_SUM_COMPARISON_UNIFORM) THEN
  ASM_SIMP_TAC[FAMILY_SUMMABLE_GAUSSIAN_MAJORANT; REAL_HALF; SUBSET_UNIV;
    IN_UNIV] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:int->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`\n:int. num_of_int(abs n)`; `t:int->bool`]
    UPPER_BOUND_FINITE_SET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `Kv:num`) THEN
  REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `Kv:num` THEN
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN X_GEN_TAC `w:complex` THEN
  REWRITE_TAC[IN_CBALL] THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM dist; jacobi_theta2] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`w:complex`; `{n:int | -- &k <= n /\ n <= &k}`]) THEN
  REWRITE_TAC[FINITE_INT_SEG] THEN ASM_SMT_TAC[DIST_SYM;
    JACOBI_THETA2_TERM_BOUND; COMPLEX_NORM_GE_RE_IM; dist; IM_SUB]);;

(* ------------------------------------------------------------------------- *)
(* Reindexing the family: the function is even in z.                         *)
(* ------------------------------------------------------------------------- *)

let JACOBI_THETA2_NEG = prove
 (`!z t. jacobi_theta2 (--z) t = jacobi_theta2 z t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[jacobi_theta2] THEN
  MP_TAC(ISPECL
   [`\n:int. --n`; `(:int)`;
    `\n. cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int n) * z +
              Cx pi * ii * Cx(real_of_int n) pow 2 * t)`]
   FAMILY_SUM_BIJECTION) THEN
  REWRITE_TAC[IN_UNIV; o_DEF] THEN ANTS_TAC THENL
   [X_GEN_TAC `y:int` THEN REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    CONJ_TAC THENL [EXISTS_TAC `--y:int` THEN INT_ARITH_TAC; INT_ARITH_TAC];
    DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; int_neg_th; CX_NEG] THEN GEN_TAC THEN
    AP_TERM_TAC THEN CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* A family over the integers as a series that pairs n >= 0 with -n - 1.     *)
(* ------------------------------------------------------------------------- *)

let FAMILY_SUMS_INT_SHIFTED_SERIES = prove
 (`!f:int->real^N l.
        (f family_sums l) (:int)
        ==> ((\n. f(&n) + f(-- &n - &1)) sums l) (from 0)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FAMILY_SUMS_SUMMABLE) THEN
  SUBGOAL_THEN
   `l:real^N = infsum (from 0) (\n. (f:int->real^N)(&n)) +
               infsum (from 1) (\n. f(--(&n)))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[FAMILY_SUM_UNIQUE; FAMILY_SUM_INT];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o
    GEN_REWRITE_RULE I [SPECL [`f:int->real^N`; `0`; `1`]
      FAMILY_SUMMABLE_INT]) THEN
  DISCH_THEN(CONJUNCTS_THEN
    (ASSUME_TAC o MATCH_MP SERIES_LIFT_ABSCONV_IMP_CONV)) THEN
  MATCH_MP_TAC SERIES_ADD THEN ASM_REWRITE_TAC[SUMS_INFSUM] THEN
  MP_TAC(ISPECL [`1`; `\n. (f:int->real^N)(--(&n))`;
                 `infsum (from 1) (\n. (f:int->real^N)(--(&n)))`; `0`]
    SUMS_REINDEX) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES; SUMS_INFSUM; GSYM INT_OF_NUM_ADD;
    INT_ARITH `--(n + &1):int = --n - &1`]);;

(* ------------------------------------------------------------------------- *)
(* The functional equation for real z and t on the imaginary axis: both      *)
(* sides of THETA_INVERSION_EVEN (Multivariate/poisson_summation.ml) are     *)
(* values of the theta function.                                             *)
(* ------------------------------------------------------------------------- *)

let JACOBI_THETA2_REAL_LEFT = prove
 (`!t a. &0 < t
         ==> jacobi_theta2 (Cx a) (ii * Cx(inv t)) =
             Cx(&1 + &2 * real_infsum (from 1)
                  (\n. exp(--(pi * &n pow 2 / t)) * cos(&2 * pi * &n * a)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o SPEC `a:real` o
    MATCH_MP THETA_INVERSION_EVEN) THEN
  REWRITE_TAC[GSYM REAL_SUMS_INFSUM; REAL_SUMS_COMPLEX; o_DEF] THEN
  DISCH_THEN(MP_TAC o SPEC `Cx(&2)` o MATCH_MP SERIES_COMPLEX_LMUL) THEN
  MP_TAC(SPECL [`Cx a`; `ii * Cx(inv t)`] FAMILY_SUMS_JACOBI_THETA2) THEN
  ASM_REWRITE_TAC[IM_MUL_II; RE_CX; REAL_LT_INV_EQ] THEN
  DISCH_THEN(MP_TAC o MATCH_MP FAMILY_SUMS_INT_SERIES) THEN
  REWRITE_TAC[int_neg_th; int_of_num_th; CX_NEG; COMPLEX_MUL_LZERO;
              COMPLEX_MUL_RZERO; COMPLEX_POW_ZERO; ARITH; COMPLEX_ADD_LID;
              CEXP_0] THEN
  SUBGOAL_THEN
   `!n. cexp(Cx(&2) * Cx pi * ii * Cx(&n) * Cx a +
             Cx pi * ii * Cx(&n) pow 2 * ii * Cx(inv t)) +
        cexp(Cx(&2) * Cx pi * ii * --Cx(&n) * Cx a +
             Cx pi * ii * (--Cx(&n)) pow 2 * ii * Cx(inv t)) =
        Cx(&2) * Cx(exp(--(pi * &n pow 2 / t)) * cos(&2 * pi * &n * a))`
   (fun th -> REWRITE_TAC[th])
  THENL
   [GEN_TAC THEN
    SUBGOAL_THEN
     `Cx(&2) * Cx pi * ii * Cx(&n) * Cx a +
      Cx pi * ii * Cx(&n) pow 2 * ii * Cx(inv t) =
      Cx(--(pi * &n pow 2 / t)) + ii * Cx(&2 * pi * &n * a) /\
      Cx(&2) * Cx pi * ii * --Cx(&n) * Cx a +
      Cx pi * ii * (--Cx(&n)) pow 2 * ii * Cx(inv t) =
      Cx(--(pi * &n pow 2 / t)) + ii * Cx(--(&2 * pi * &n * a))`
     (CONJUNCTS_THEN SUBST1_TAC)
    THENL
     [REWRITE_TAC[real_div; CX_NEG; CX_MUL; CX_POW] THEN
      MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    REWRITE_TAC[CEXP_ADD; CEXP_EULER; GSYM CX_EXP; GSYM CX_COS; GSYM CX_SIN;
      COS_NEG; SIN_NEG; CX_NEG; CX_MUL] THEN CONV_TAC COMPLEX_RING;
    REWRITE_TAC[IMP_IMP] THEN
    DISCH_THEN(MP_TAC o MATCH_MP SERIES_UNIQUE) THEN
    REWRITE_TAC[CX_ADD; CX_MUL] THEN CONV_TAC COMPLEX_RING]);;

let JACOBI_THETA2_REAL_RIGHT = prove
 (`!t a. &0 < t
         ==> cexp(--(Cx pi * Cx t * Cx a pow 2)) *
             jacobi_theta2 (ii * Cx t * Cx a) (ii * Cx t) =
             Cx(inv(sqrt t) *
                (&1 + &2 * real_infsum (from 1)
                  (\n. exp(--(pi * &n pow 2 / t)) * cos(&2 * pi * &n * a))))`,
  let lemma = prove
   (`!t a m. cexp(--(Cx pi * Cx t * Cx a pow 2)) *
             cexp(Cx(&2) * Cx pi * ii * Cx m * ii * Cx t * Cx a +
                  Cx pi * ii * Cx m pow 2 * ii * Cx t) =
             Cx(exp(--(pi * t * (m + a) pow 2)))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[CX_EXP; GSYM CEXP_ADD] THEN
    AP_TERM_TAC THEN REWRITE_TAC[CX_NEG; CX_MUL; CX_POW; CX_ADD] THEN
    MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_RING) in
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o SPEC `a:real` o
    MATCH_MP THETA_INVERSION_EVEN) THEN
  REWRITE_TAC[REAL_SUMS_COMPLEX; o_DEF] THEN
  MP_TAC(SPECL [`ii * Cx t * Cx a`; `ii * Cx t`]
    FAMILY_SUMS_JACOBI_THETA2) THEN
  ASM_REWRITE_TAC[IM_MUL_II; RE_CX] THEN
  DISCH_THEN(MP_TAC o SPEC `cexp(--(Cx pi * Cx t * Cx a pow 2))` o
    MATCH_MP FAMILY_SUMS_COMPLEX_LMUL) THEN
  DISCH_THEN(MP_TAC o MATCH_MP FAMILY_SUMS_INT_SHIFTED_SERIES) THEN
  REWRITE_TAC[int_neg_th; int_sub_th; int_of_num_th; lemma;
    REAL_RING `(-- n - &1 + a) pow 2 = (n + &1 - a) pow 2`; GSYM CX_ADD;
    IMP_IMP] THEN
  DISCH_THEN(ACCEPT_TAC o MATCH_MP SERIES_UNIQUE));;

let JACOBI_THETA2_INVERSION_REAL = prove
 (`!t a. &0 < t
         ==> jacobi_theta2 (Cx a) (ii * Cx(inv t)) =
             Cx(sqrt t) * cexp(--(Cx pi * Cx t * Cx a pow 2)) *
             jacobi_theta2 (ii * Cx t * Cx a) (ii * Cx t)`,
  ASM_SIMP_TAC[JACOBI_THETA2_REAL_LEFT; JACOBI_THETA2_REAL_RIGHT; GSYM CX_MUL;
    REAL_MUL_ASSOC; REAL_MUL_RINV; SQRT_POS_LT; REAL_LT_IMP_NZ;
    REAL_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* Analytic continuation in z (t on the imaginary axis).                     *)
(* ------------------------------------------------------------------------- *)

let JACOBI_THETA2_INVERSION_IMAGINARY_AXIS = prove
 (`!t. &0 < t
       ==> !z. jacobi_theta2 z (ii * Cx(inv t)) =
               Cx(sqrt t) * cexp(--(Cx pi * Cx t * z pow 2)) *
               jacobi_theta2 (ii * Cx t * z) (ii * Cx t)`,
  GEN_TAC THEN DISCH_TAC THEN ONCE_REWRITE_TAC[GSYM COMPLEX_SUB_0] THEN
  MP_TAC(ISPECL
   [`\z. jacobi_theta2 z (ii * Cx(inv t)) -
         Cx(sqrt t) * cexp(--(Cx pi * Cx t * z pow 2)) *
         jacobi_theta2 (ii * Cx t * z) (ii * Cx t)`;
    `(:complex)`; `{Cx a | a IN (:real)}`; `Cx(&0)`]
   ANALYTIC_CONTINUATION) THEN
  REWRITE_TAC[IN_UNIV; OPEN_UNIV; CONNECTED_UNIV; SUBSET_UNIV] THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[HOLOMORPHIC_ON_JACOBI_THETA2_COMPOSE; OPEN_UNIV;
                   HOLOMORPHIC_ON_ID; HOLOMORPHIC_ON_CONST; IM_MUL_II;
                   RE_CX; REAL_LT_INV_EQ];
      MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
      REWRITE_TAC[HOLOMORPHIC_ON_CONST] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN CONJ_TAC THENL
       [HOLOMORPHIC_ARITH_TAC;
        MATCH_MP_TAC HOLOMORPHIC_ON_JACOBI_THETA2_COMPOSE THEN
        ASM_REWRITE_TAC[OPEN_UNIV; HOLOMORPHIC_ON_CONST; IM_MUL_II; RE_CX] THEN
        HOLOMORPHIC_ARITH_TAC]];
    REWRITE_TAC[LIMPT_APPROACHABLE; EXISTS_IN_GSPEC] THEN
    X_GEN_TAC `e:real` THEN DISCH_TAC THEN EXISTS_TAC `e / &2` THEN
    REWRITE_TAC[CX_INJ; dist; COMPLEX_SUB_RZERO; COMPLEX_NORM_CX] THEN
    ASM_REAL_ARITH_TAC;
    ASM_SIMP_TAC[FORALL_IN_GSPEC; COMPLEX_SUB_0;
                 JACOBI_THETA2_INVERSION_REAL]]);;

(* ------------------------------------------------------------------------- *)
(* Analytic continuation in t: the functional equation.                      *)
(* ------------------------------------------------------------------------- *)

let OPEN_CONNECTED_UPPER_HALF = prove
 (`open {t | &0 < Im t} /\ connected {t | &0 < Im t}`,
  REWRITE_TAC[GSYM real_gt; OPEN_HALFSPACE_IM_GT] THEN
  MATCH_MP_TAC CONVEX_CONNECTED THEN REWRITE_TAC[CONVEX_HALFSPACE_IM_GT]);;

let UPPER_HALF_NZ = prove
 (`!t. &0 < Im t ==> ~(t = Cx(&0))`,
  ASM_SMT_TAC[IM_CX]);;

let HOLOMORPHIC_ON_JACOBI_THETA2_INVERSE = prove
 (`!z. (\t. inv(csqrt(--ii * t)) * cexp(--(Cx pi * ii * z pow 2 / t)) *
            jacobi_theta2 (z / t) (--inv t))
       holomorphic_on {t | &0 < Im t}`,
  GEN_TAC THEN MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_INV THEN
    SIMP_TAC[CSQRT_EQ_0; COMPLEX_ENTIRE; COMPLEX_NEG_EQ_0; II_NZ; IN_ELIM_THM;
      UPPER_HALF_NZ] THEN
    MP_TAC(ISPECL [`\t:complex. --ii * t`; `csqrt`; `{t | &0 < Im t}`;
                   `{w | &0 < Re w}`] HOLOMORPHIC_ON_COMPOSE_GEN) THEN
    REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL
     [HOLOMORPHIC_ARITH_TAC;
      MATCH_MP_TAC HOLOMORPHIC_ON_CSQRT THEN SIMP_TAC[IN_ELIM_THM];
      REWRITE_TAC[IN_ELIM_THM; COMPLEX_MUL_LNEG; RE_NEG; RE_MUL_II;
                  REAL_NEG_NEG]];
    ALL_TAC] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_CEXP_COMPOSE THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_NEG THEN
    REPEAT(MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
           REWRITE_TAC[HOLOMORPHIC_ON_CONST]) THEN
    ASM_SIMP_TAC[HOLOMORPHIC_ON_DIV; HOLOMORPHIC_ON_CONST; HOLOMORPHIC_ON_ID;
                 IN_ELIM_THM; UPPER_HALF_NZ];
    ALL_TAC] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_JACOBI_THETA2_COMPOSE THEN
  REWRITE_TAC[OPEN_CONNECTED_UPPER_HALF; IN_ELIM_THM; IM_NEG; REAL_NEG_GT0;
    IM_COMPLEX_INV_LT_0] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[HOLOMORPHIC_ON_DIV; HOLOMORPHIC_ON_CONST; HOLOMORPHIC_ON_ID;
                 IN_ELIM_THM; UPPER_HALF_NZ];
    ASM_SMT_TAC[HOLOMORPHIC_ON_NEG; HOLOMORPHIC_ON_INV; HOLOMORPHIC_ON_ID;
      UPPER_HALF_NZ]]);;

let JACOBI_THETA2_FUNCTIONAL_EQUATION = prove
 (`!z t. &0 < Im t
         ==> jacobi_theta2 z t =
             inv(csqrt(--ii * t)) * cexp(--(Cx pi * ii * z pow 2 / t)) *
             jacobi_theta2 (z / t) (--inv t)`,
  GEN_TAC THEN
  MP_TAC(ISPECL
   [`\t. jacobi_theta2 z t -
         inv(csqrt(--ii * t)) * cexp(--(Cx pi * ii * z pow 2 / t)) *
         jacobi_theta2 (z / t) (--inv t)`;
    `{t | &0 < Im t}`; `{ii * Cx s | &0 < s}`; `ii`]
   ANALYTIC_CONTINUATION) THEN
  REWRITE_TAC[OPEN_CONNECTED_UPPER_HALF; FORALL_IN_GSPEC; IN_ELIM_THM; IM_II;
              REAL_LT_01; COMPLEX_SUB_0] THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[HOLOMORPHIC_ON_SUB; HOLOMORPHIC_ON_JACOBI_THETA2_INVERSE;
      HOLOMORPHIC_ON_JACOBI_THETA2_COMPOSE; OPEN_CONNECTED_UPPER_HALF;
      HOLOMORPHIC_ON_CONST; HOLOMORPHIC_ON_ID; IN_ELIM_THM];
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_ELIM_THM; IM_MUL_II; RE_CX];
    REWRITE_TAC[LIMPT_APPROACHABLE; EXISTS_IN_GSPEC] THEN
    X_GEN_TAC `e:real` THEN DISCH_TAC THEN EXISTS_TAC `&1 + e / &2` THEN
    ONCE_REWRITE_TAC[GSYM COMPLEX_SUB_0] THEN REWRITE_TAC[dist;
      COMPLEX_RING `ii * x - ii = ii * (x - Cx(&1))`; GSYM CX_SUB;
      COMPLEX_ENTIRE; II_NZ; CX_INJ; COMPLEX_NORM_MUL; COMPLEX_NORM_II;
      COMPLEX_NORM_CX] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `s:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `--ii * ii * Cx s = Cx s /\
    Cx pi * ii * z pow 2 / (ii * Cx s) = Cx pi * Cx(inv s) * z pow 2 /\
    z / (ii * Cx s) = --(ii * Cx(inv s) * z) /\
    --inv(ii * Cx s) = ii * Cx(inv s)`
   (REPEAT_TCL CONJUNCTS_THEN SUBST1_TAC)
  THENL
   [REWRITE_TAC[CX_INV] THEN
    MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  ASM_SMT_TAC[CSQRT_CX; JACOBI_THETA2_NEG; CX_INV; SQRT_INV;
    JACOBI_THETA2_INVERSION_IMAGINARY_AXIS; REAL_LT_INV_EQ; REAL_INV_INV]);;

the_interface := mg_theta2_saved_interface;;
type_invention_error := mg_theta2_saved_tie;;
