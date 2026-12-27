(* ========================================================================= *)
(* The theta series of a residue class and its inversion formula.            *)
(*                                                                           *)
(*   theta_class N r z = the sum over the integers n = r (mod N) of          *)
(*                       exp(2 pi i n^2 z),                                  *)
(*                                                                           *)
(* the part of the theta series jacobi_theta z of Modular/theta.ml that      *)
(* belongs to the residue class of r modulo N, defined as the sum of a       *)
(* family over a set of integers in the sense of                             *)
(* Multivariate/family_sums.ml. (For N = 0 the class is {r} and the series   *)
(* has the one term exp(2 pi i r^2 z).)                                      *)
(*                                                                           *)
(* The series (z is in the upper half-plane, &0 < Im z):                     *)
(*   FAMILY_SUMMABLE_THETA_CLASS, FAMILY_SUMS_THETA_CLASS: the family is     *)
(*     summable, and theta_class N r z is its sum.                           *)
(*   THETA_CLASS_CONG, THETA_CLASS_NEG: theta_class N r depends on r modulo  *)
(*     N only, and it is the same for r and -r.                              *)
(*   FAMILY_SUMS_THETA_CLASSES: if the function c on the integers has the    *)
(*     period N > 0, then the sum over all integers n of                     *)
(*     c(n) exp(2 pi i n^2 z) is the sum of the c(s) theta_class N s z over  *)
(*     s = 0, ..., N - 1.                                                    *)
(*   THETA_CLASS_QSERIES, HOLOMORPHIC_ON_THETA_CLASS: it is the sum of a     *)
(*     series in nome (&1) z whose coefficient of index m is the number of   *)
(*     the integers x = r (mod N) with x^2 = m; so it is holomorphic on the  *)
(*     upper half-plane.                                                     *)
(*                                                                           *)
(* The inversion formula:                                                    *)
(*   THETA_CLASS_INVERSION: for N > 0 and z in the upper half-plane,         *)
(*       theta_class N r (-1 / (4 z)) =                                      *)
(*       csqrt(-2 i z) / N *                                                 *)
(*       sum_{s = 0}^{N - 1} exp(2 pi i s r / N) theta_class N s (z / N^2)   *)
(*     with the principal square root (the real part of -2 i z is positive). *)
(*     For N = 1 this is JACOBI_THETA_INVERSION of Modular/theta.ml. With    *)
(*     theta(z; h, N) = theta_class N h (z / (2 N)), the sum of the          *)
(*     exp(2 pi i m^2 z / (2 N)) over the m = h (mod N), it reads            *)
(*       theta(-1 / z; k, N) =                                               *)
(*       N^(-1/2) (-i z)^(1/2) *                                             *)
(*       sum_{h mod N} exp(2 pi i h k / N) theta(z; h, N).                   *)
(*   THETA_CLASS_INVERSION_IMAGINARY_AXIS: the formula at z = i t, t > 0,    *)
(*     where the root is the real number sqrt(2 t).                          *)
(*                                                                           *)
(* General lemmas on the way:                                                *)
(*   FAMILY_SUMS_INT_RESIDUES: if a family over the integers has a sum over  *)
(*     each residue class modulo N > 0, then it has a sum over the integers, *)
(*     the sum of the sums over the classes of 0, ..., N - 1.                *)
(*   FAMILY_SUMS_INT_SERIES_PAIRED: the sum of a family f over the integers  *)
(*     is the sum of the series with the terms f(n) + f(-(n + 1)), n >= 0.   *)
(*   CEXP_2PI_II_INT_CONG: exp(2 pi i a / N) depends on the integer a modulo *)
(*     N only.                                                               *)
(*   INT_CONG_NUM_OF_INT_REM: for i < N, an integer x is congruent to i      *)
(*     modulo N iff num_of_int(x rem &N) = i.                                *)
(*                                                                           *)
(* Method. The class of r modulo N is the image of the integers under        *)
(* m |-> r + N m, so at z = i t / (2 N^2), t > 0, the series is the sum over *)
(* all integers m of exp(-pi t (m + r / N)^2). By THETA_INVERSION_EVEN of    *)
(* Multivariate/poisson_summation.ml (Poisson summation for the Gaussian,    *)
(* with a real shift) this is                                                *)
(*   t^(-1/2) (1 + 2 sum_{n >= 1} exp(-pi n^2 / t) cos(2 pi n r / N)),       *)
(* and the sum in brackets is the sum over all integers n of                 *)
(* exp(2 pi i n r / N) exp(-pi n^2 / t), the terms of n and -n taken         *)
(* together. The first factor has the period N in n, so this sum is the      *)
(* combination of the series of the classes modulo N at i / (2 t) with the   *)
(* coefficients exp(2 pi i s r / N). This is the formula on the imaginary    *)
(* axis. Both of its sides are holomorphic on the upper half-plane, so they  *)
(* agree there (ANALYTIC_CONTINUATION_UPPER_HALFPLANE_II_CX).                *)
(*                                                                           *)
(* Sources: G. Shimura, On modular forms of half integral weight (Annals of  *)
(* Mathematics 97, 1973), where the formula is stated for the series         *)
(* theta(z; h, N) with an additional factor m^nu; H. Iwaniec, Topics in      *)
(* Classical Automorphic Forms, chapter 10, for the proof by Poisson         *)
(* summation.                                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 14 of the 24 theorems of this file are kept.  *)

needs "Modular/theta.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Residue classes of integers: the residue of x modulo N as a natural       *)
(* number, and exp(2 pi i a / N) as a function of a modulo N.                *)
(* ------------------------------------------------------------------------- *)

let INT_CONG_NUM_OF_INT_REM = prove
 (`!N i x. i < N
           ==> ((x == &i) (mod &N) <=> num_of_int(x rem &N) = i)`,
  ASM_SMT_TAC[INT_REM_LT; INT_REM_EQ]);;

let CEXP_2PI_II_INT_CONG = prove
 (`!N a b. (a == b) (mod &N)
           ==> cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int a) / Cx(&N)) =
               cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int b) / Cx(&N))`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `N = 0` THEN
  ASM_SIMP_TAC[INT_CONG_MOD_0] THEN
  SUBGOAL_THEN `~(Cx(&N) = Cx(&0))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; ALL_TAC] THEN
  REWRITE_TAC[INT_CONG; int_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:int` MP_TAC) THEN
  REWRITE_TAC[INT_ARITH `a - b:int = N * d <=> a = b + N * d`] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `Cx(&2) * Cx pi * ii * Cx(real_of_int(b + &N * d)) / Cx(&N) =
    Cx(&2) * Cx pi * ii * Cx(real_of_int b) / Cx(&N) +
    Cx(&2 * real_of_int d * pi) * ii`
  SUBST1_TAC THENL
   [REWRITE_TAC[int_add_th; int_mul_th; int_of_num_th; CX_ADD; CX_MUL] THEN
    UNDISCH_TAC `~(Cx(&N) = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
    SIMP_TAC[CEXP_ADD; CEXP_INTEGER_2PI; INTEGER_REAL_OF_INT;
      COMPLEX_MUL_RID]]);;

(* ------------------------------------------------------------------------- *)
(* Families over the integers: the sum over the residue classes modulo N,    *)
(* and the series that pairs n >= 0 with -(n + 1).                           *)
(* ------------------------------------------------------------------------- *)

let FAMILY_SUMS_INT_RESIDUES = prove
 (`!N (f:int->real^M) l.
        ~(N = 0) /\
        (!i. i < N ==> (f family_sums l i) {n | (n == &i) (mod &N)})
        ==> (f family_sums vsum (0..N-1) l) (:int)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`(:int)`; `0..N-1`;
    `\i n. if n IN {n:int | (n == &i) (mod &N)}
           then (f:int->real^M) n else vec 0`;
    `l:num->real^M`] FAMILY_SUMS_VSUM) THEN
  REWRITE_TAC[FINITE_NUMSEG; FAMILY_SUMS_RESTRICT; IN_NUMSEG; LE_0] THEN
  ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] FAMILY_SUMS_EQ) THEN
  X_GEN_TAC `x:int` THEN DISCH_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
  TRANS_TAC EQ_TRANS
   `vsum (0..N-1)
      (\i. if i = num_of_int(x rem &N) then (f:int->real^M) x else vec 0)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_NUMSEG; LE_0] THEN ASM_SMT_TAC[INT_CONG_NUM_OF_INT_REM];
    REWRITE_TAC[VSUM_DELTA; IN_NUMSEG; LE_0] THEN
    ASM_SMT_TAC[]]);;

let FAMILY_SUMS_INT_SERIES_PAIRED = prove
 (`!f:int->real^N l.
        (f family_sums l) (:int)
        ==> ((\n. f(&n) + f(--(&n + &1))) sums l) (from 0)`,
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
  ASM_REWRITE_TAC[ADD_CLAUSES; SUMS_INFSUM; GSYM INT_OF_NUM_ADD]);;

(* ------------------------------------------------------------------------- *)
(* The theta series of the residue class of r modulo N, as the sum of a      *)
(* family over the class.                                                    *)
(* ------------------------------------------------------------------------- *)

let theta_class = new_definition
 `theta_class (N:num) (r:int) (z:complex) =
        family_sum {n:int | (n == r) (mod &N)}
                   (\n. cexp(Cx(&2) * Cx pi * ii *
                             Cx(real_of_int n) pow 2 * z))`;;

let FAMILY_SUMMABLE_THETA_CLASS = prove
 (`!N r z. &0 < Im z
           ==> family_summable {n:int | (n == r) (mod &N)}
                 (\n. cexp(Cx(&2) * Cx pi * ii *
                           Cx(real_of_int n) pow 2 * z))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUMMABLE_SUBSET THEN
  ASM_MESON_TAC[FAMILY_SUMMABLE_JACOBI_THETA; SUBSET_UNIV]);;

let FAMILY_SUMS_THETA_CLASS = prove
 (`!N r z. &0 < Im z
           ==> ((\n. cexp(Cx(&2) * Cx pi * ii *
                          Cx(real_of_int n) pow 2 * z))
                family_sums theta_class N r z) {n:int | (n == r) (mod &N)}`,
  REWRITE_TAC[theta_class; FAMILY_SUMS_FAMILY_SUM;
    FAMILY_SUMMABLE_THETA_CLASS]);;

(* ------------------------------------------------------------------------- *)
(* The dependence on the class: congruent r, and the class of -r.            *)
(* ------------------------------------------------------------------------- *)

let THETA_CLASS_CONG = prove
 (`!N r r'. (r == r') (mod &N) ==> theta_class N r = theta_class N r'`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; theta_class] THEN
  GEN_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
  POP_ASSUM MP_TAC THEN CONV_TAC INTEGER_RULE);;

let THETA_CLASS_NEG = prove
 (`!N r z. theta_class N (--r) z = theta_class N r z`,
  REPEAT GEN_TAC THEN REWRITE_TAC[theta_class; family_sum] THEN
  AP_TERM_TAC THEN ABS_TAC THEN
  MP_TAC(ISPECL
   [`{n:int | (n == r) (mod &N)}`;
    `\n. cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int n) pow 2 * z)`;
    `l:complex`] FAMILY_SUMS_REFLECT) THEN
  REWRITE_TAC[int_neg_th; CX_NEG; COMPLEX_POW_NEG; ARITH] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `n:int` THEN EQ_TAC THENL
   [DISCH_TAC THEN EXISTS_TAC `--n:int` THEN
    REWRITE_TAC[INT_NEG_NEG] THEN POP_ASSUM MP_TAC THEN
    CONV_TAC INTEGER_RULE;
    CONV_TAC INTEGER_RULE]);;

(* ------------------------------------------------------------------------- *)
(* Sums over all integers with coefficients of period N as combinations of   *)
(* the series of the classes.                                                *)
(* ------------------------------------------------------------------------- *)

let FAMILY_SUMS_THETA_CLASSES = prove
 (`!N c z. ~(N = 0) /\ (!m n. (m == n) (mod &N) ==> c m = c n) /\ &0 < Im z
           ==> ((\n. c n * cexp(Cx(&2) * Cx pi * ii *
                                Cx(real_of_int n) pow 2 * z))
                family_sums
                vsum (0..N-1) (\i. c(&i) * theta_class N (&i) z)) (:int)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC FAMILY_SUMS_INT_RESIDUES THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN MATCH_MP_TAC FAMILY_SUMS_EQ THEN
  ASM_SMT_TAC[FAMILY_SUMS_COMPLEX_LMUL; FAMILY_SUMS_THETA_CLASS]);;

(* ------------------------------------------------------------------------- *)
(* The q-series, and holomorphy.                                             *)
(* ------------------------------------------------------------------------- *)

let THETA_CLASS_QSERIES = prove
 (`!N r z. &0 < Im z
           ==> ((\n. Cx(&(CARD {x:int | (x == r) (mod &N) /\ x pow 2 = &n})) *
                     nome (&1) z pow n) sums theta_class N r z) (from 0)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL
   [`&1`; `{n:int | (n == r) (mod &N)}`; `\x:int. num_of_int(abs x) EXP 2`;
    `theta_class N r`; `&0`] QSERIES_FAMILY_SUMS_NOME_POW) THEN
  SIMP_TAC[GSYM JACOBI_THETA_TERM; FAMILY_SUMS_THETA_CLASS; IN_ELIM_THM;
    INT_SQUARE_EQ_NUM]);;

let HOLOMORPHIC_ON_THETA_CLASS = prove
 (`!N r. theta_class N r holomorphic_on upper_halfplane`,
  REPEAT GEN_TAC THEN REWRITE_TAC[upper_halfplane] THEN
  MATCH_MP_TAC QSERIES_IMP_HOLOMORPHIC THEN EXISTS_TAC `&1` THEN
  ASM_MESON_TAC[REAL_LT_01; THETA_CLASS_QSERIES]);;

(* ------------------------------------------------------------------------- *)
(* The inversion formula on the imaginary axis. With a = r / N, the series   *)
(* of the class at i t / (2 N^2) is the left side of THETA_INVERSION_EVEN of *)
(* Multivariate/poisson_summation.ml, and the right side of that is the      *)
(* combination of the series of all classes at i / (2 t).                    *)
(* ------------------------------------------------------------------------- *)

let THETA_CLASS_INVERSION_IMAGINARY_AXIS = prove
 (`!N r t. ~(N = 0) /\ &0 < t
           ==> theta_class N r (ii * Cx(inv(&4 * t))) =
               Cx(sqrt(&2 * t) / &N) *
               vsum (0..N-1)
                 (\s. cexp(Cx(&2) * Cx pi * ii *
                           Cx(real_of_int(&s * r)) / Cx(&N)) *
                      theta_class N (&s) (ii * Cx(t / &N pow 2)))`,
  let lemma1 = prove
   (`!N r t. ~(N = 0) /\ &0 < t
             ==> theta_class N r (ii * Cx(t / (&2 * &N pow 2))) =
                 Cx(inv(sqrt t) *
                    (&1 + &2 * real_infsum (from 1)
                       (\n. exp(--(pi * &n pow 2 / t)) *
                            cos(&2 * pi * &n * (real_of_int r / &N)))))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~(Cx(&N) = Cx(&0))` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; ALL_TAC] THEN
    MP_TAC(SPECL [`N:num`; `r:int`; `ii * Cx(t / (&2 * &N pow 2))`]
      FAMILY_SUMS_THETA_CLASS) THEN
    ASM_SIMP_TAC[IM_MUL_II; RE_CX; REAL_LT_DIV; REAL_LT_MUL; REAL_POW_LT;
                 REAL_OF_NUM_LT; LT_NZ; ARITH] THEN
    SUBGOAL_THEN
     `{n:int | (n == r) (mod &N)} = IMAGE (\m. r + &N * m) (:int)`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE; IN_UNIV] THEN
      ASM_SMT_TAC[INT_CONG; int_divides];
      ALL_TAC] THEN
    ASM_SIMP_TAC[FAMILY_SUMS_REINDEX; INT_EQ_ADD_LCANCEL; INT_EQ_MUL_LCANCEL;
                 INT_OF_NUM_EQ] THEN
    DISCH_THEN(MP_TAC o MATCH_MP FAMILY_SUMS_INT_SERIES_PAIRED) THEN
    MP_TAC(SPECL [`t:real`; `real_of_int r / &N`] THETA_INVERSION_EVEN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    REWRITE_TAC[REAL_SUMS_COMPLEX; o_DEF; IMP_IMP] THEN
    MATCH_MP_TAC(MESON[SERIES_UNIQUE]
     `(f:num->complex) = g
      ==> (f sums a) s /\ (g sums b) s ==> b = a`) THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN
    REWRITE_TAC[CX_ADD; CX_EXP] THEN BINOP_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[int_add_th; int_mul_th; int_of_num_th; int_neg_th; CX_ADD;
                CX_MUL; CX_NEG; CX_DIV; CX_POW; CX_SUB] THEN
    UNDISCH_TAC `~(Cx(&N) = Cx(&0))` THEN MP_TAC COMPLEX_POW_II_2 THEN
    CONV_TAC COMPLEX_FIELD)
  and lemma2 = prove
   (`!x e. Cx(&2 * exp e * cos x) =
           cexp(ii * Cx x) * cexp(Cx e) + cexp(--ii * Cx x) * cexp(Cx e)`,
    REPEAT GEN_TAC THEN REWRITE_TAC[CX_MUL; CX_EXP; CX_COS; ccos] THEN
    CONV_TAC COMPLEX_FIELD) in
  let lemma3 = prove
   (`!N r t. ~(N = 0) /\ &0 < t
             ==> vsum (0..N-1)
                   (\j. cexp(Cx(&2) * Cx pi * ii *
                             Cx(real_of_int(&j * r)) / Cx(&N)) *
                        theta_class N (&j) (ii * Cx(inv(&2 * t)))) =
                 Cx(&1 + &2 * real_infsum (from 1)
                      (\n. exp(--(pi * &n pow 2 / t)) *
                           cos(&2 * pi * &n * (real_of_int r / &N))))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`N:num`;
      `\k:int. cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int(k * r)) / Cx(&N))`;
      `ii * Cx(inv(&2 * t))`] FAMILY_SUMS_THETA_CLASSES) THEN
    ASM_REWRITE_TAC[IM_MUL_II; RE_CX; REAL_LT_INV_EQ] THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC CEXP_2PI_II_INT_CONG THEN
      POP_ASSUM MP_TAC THEN CONV_TAC INTEGER_RULE;
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP FAMILY_SUMS_INT_SERIES) THEN
    MP_TAC(SPECL [`t:real`; `real_of_int r / &N`] THETA_INVERSION_EVEN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[GSYM REAL_SUMS_INFSUM] THEN
    DISCH_THEN(MP_TAC o SPEC `&2` o MATCH_MP REAL_SERIES_LMUL) THEN
    REWRITE_TAC[REAL_SUMS_COMPLEX; o_DEF; IMP_IMP] THEN
    MATCH_MP_TAC(MESON[SERIES_UNIQUE]
     `(f:num->complex) = g /\ (a = b ==> p)
      ==> (f sums a) s /\ (g sums b) s ==> p`) THEN
    CONJ_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN
      GEN_REWRITE_TAC LAND_CONV [lemma2] THEN
      BINOP_TAC THEN BINOP_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[int_mul_th; int_neg_th; int_of_num_th; CX_NEG; CX_MUL;
                  CX_DIV; CX_POW; CX_INV] THEN
      MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_FIELD;
      REWRITE_TAC[INT_MUL_LZERO; int_of_num_th; complex_div;
                  COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO; COMPLEX_POW_ZERO;
                  ARITH; CEXP_0; COMPLEX_MUL_LID; CX_ADD] THEN
      MATCH_ACCEPT_TAC(COMPLEX_RING
       `a = v - Cx(&1) ==> v = Cx(&1) + a`)]) in
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &N` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ]; ALL_TAC] THEN
  MP_TAC(SPECL [`N:num`; `r:int`; `&N pow 2 / (&2 * t)`] lemma3) THEN
  MP_TAC(SPECL [`N:num`; `r:int`; `&N pow 2 / (&2 * t)`] lemma1) THEN
  SUBGOAL_THEN
   `(&N pow 2 / (&2 * t)) / (&2 * &N pow 2) = inv(&4 * t) /\
    inv(&2 * &N pow 2 / (&2 * t)) = t / &N pow 2 /\
    inv(sqrt(&N pow 2 / (&2 * t))) = sqrt(&2 * t) / &N`
   (fun th -> REWRITE_TAC[th])
  THENL
   [ASM_SIMP_TAC[SQRT_DIV; POW_2_SQRT; REAL_LT_IMP_LE; REAL_INV_DIV] THEN
    MAP_EVERY UNDISCH_TAC [`&0 < &N`; `&0 < t`] THEN CONV_TAC REAL_FIELD;
    ASM_SIMP_TAC[CX_MUL; REAL_LT_DIV; REAL_POW_LT; REAL_LT_MUL; REAL_OF_NUM_LT;
      ARITH]]);;

(* ------------------------------------------------------------------------- *)
(* The inversion formula on the upper half-plane: both sides are             *)
(* holomorphic there and agree on the imaginary axis.                        *)
(* ------------------------------------------------------------------------- *)

let THETA_CLASS_INVERSION = prove
 (`!N r z. ~(N = 0) /\ &0 < Im z
           ==> theta_class N r (--inv(Cx(&4) * z)) =
               csqrt(--(Cx(&2) * ii * z)) / Cx(&N) *
               vsum (0..N-1)
                    (\s. cexp(Cx(&2) * Cx pi * ii *
                              Cx(real_of_int(&s * r)) / Cx(&N)) *
                         theta_class N (&s) (z / Cx(&N) pow 2))`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `N = 0` THEN ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`z:complex`,`z:complex`) THEN
  SUBGOAL_THEN `&0 < &N /\ ~(Cx(&N) = Cx(&0))` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; REAL_OF_NUM_LT; LT_NZ];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM IN_UPPER_HALFPLANE] THEN
  MATCH_MP_TAC ANALYTIC_CONTINUATION_UPPER_HALFPLANE_II_CX THEN
  SIMP_TAC[HOLOMORPHIC_ON_COMPOSE_NEG_INV_UPPER_HALFPLANE;
           HOLOMORPHIC_ON_THETA_CLASS; REAL_OF_NUM_LT; ARITH] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[HOLOMORPHIC_ON_DIV; HOLOMORPHIC_ON_CONST; REAL_OF_NUM_LT;
                   ARITH; HOLOMORPHIC_ON_CSQRT_UPPER_HALFPLANE];
      MATCH_MP_TAC HOLOMORPHIC_ON_VSUM THEN
      REWRITE_TAC[FINITE_NUMSEG] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
      REWRITE_TAC[HOLOMORPHIC_ON_CONST] THEN
      MP_TAC(ISPECL
       [`\z. z / Cx(&N) pow 2`; `theta_class N (&j)`; `upper_halfplane`;
        `upper_halfplane`] HOLOMORPHIC_ON_COMPOSE_GEN) THEN
      REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[HOLOMORPHIC_ON_THETA_CLASS; HOLOMORPHIC_ON_DIV;
        HOLOMORPHIC_ON_ID; HOLOMORPHIC_ON_CONST; COMPLEX_POW_EQ_0;
        IN_UPPER_HALFPLANE; GSYM CX_POW; IM_DIV_CX; REAL_LT_DIV; REAL_POW_LT]];
    X_GEN_TAC `t:real` THEN DISCH_TAC THEN
    MP_TAC(SPEC_ALL THETA_CLASS_INVERSION_IMAGINARY_AXIS) THEN
    SUBGOAL_THEN
     `--inv(Cx(&4) * ii * Cx t) = ii * Cx(inv(&4 * t)) /\
      --(Cx(&2) * ii * ii * Cx t) = Cx(&2 * t) /\
      (ii * Cx t) / Cx(&N) pow 2 = ii * Cx(t / &N pow 2)`
    (CONJUNCTS_THEN2 SUBST1_TAC (CONJUNCTS_THEN SUBST1_TAC)) THENL
     [REWRITE_TAC[CX_DIV; CX_INV; CX_MUL; CX_POW] THEN
      MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_FIELD;
      ASM_SIMP_TAC[CSQRT_CX; REAL_ARITH `&0 < t ==> &0 <= &2 * t`; CX_DIV]]]);;
