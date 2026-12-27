(* ========================================================================= *)
(* Poisson summation over an arithmetic progression with a periodic weight.  *)
(*                                                                           *)
(* Let W be a complex function on the integers with the period N > 0, let x  *)
(* be real and y > 0, t > 0. Write u_c = (x + c) / y for an integer c and    *)
(* xi_n = n y / N for an integer n, and let                                  *)
(*                                                                           *)
(*   What(n) = sum_{j = 0}^{N - 1} W(j) exp(2 pi i n j / N)                  *)
(*                                                                           *)
(* be the finite Fourier transform of W (written out in the statements as a  *)
(* vsum over 0..N-1). All infinite sums are sums of families over the        *)
(* integers in the sense of Multivariate/family_sums.ml.                     *)
(*                                                                           *)
(*   POISSON_PROGRESSION: for k = 0, 1, 2,                                   *)
(*       sum_{c in Z} W(c) u_c^k exp(-t u_c^2) =                             *)
(*       (y / N) sqrt(pi / t) *                                              *)
(*       sum_{n in Z} What(n) h_k(xi_n) exp(-pi^2 xi_n^2 / t)                *)
(*                    exp(2 pi i n x / N)                                    *)
(*     with h_0 = 1, h_1(xi) = -i pi xi / t and                              *)
(*     h_2(xi) = 1 / (2 t) - pi^2 xi^2 / t^2.                                *)
(*   POISSON_PROGRESSION_GEN: the same for the factor c0 + c1 u_c + c2 u_c^2 *)
(*     with real c0, c1, c2 in the place of u_c^k, where the dual sum has    *)
(*     the factor c0 h_0 + c1 h_1 + c2 h_2.                                  *)
(*   POISSON_PROGRESSION_SUMMABLE: for every k the families                  *)
(*       c |-> W(c) u_c^k exp(-t u_c^2),                                     *)
(*       n |-> What(n) xi_n^k exp(-pi^2 xi_n^2 / t) exp(2 pi i n x / N)      *)
(*     are summable over the integers.                                       *)
(*   POISSON_PROGRESSION_KM: for the factor (t / pi) u_c^2 - 1 / (2 pi),     *)
(*       sum_{c in Z} W(c) ((t / pi) u_c^2 - 1 / (2 pi)) exp(-t u_c^2) =     *)
(*       (y / N) *                                                           *)
(*       sum_{n in Z} What(n) (-(pi sqrt pi / (t sqrt t)) xi_n^2)            *)
(*                    exp(-pi^2 xi_n^2 / t) exp(2 pi i n x / N).             *)
(*     The function ((t / pi) u^2 - 1 / (2 pi)) exp(-t u^2) of u is          *)
(*     1 / (4 pi t) times the second derivative of exp(-t u^2) (for t = pi   *)
(*     it is the Schwartz function of Kudla and Millson in one variable);    *)
(*     its integral over the line is 0, and so the dual sum has no term of   *)
(*     n = 0.                                                                *)
(*                                                                           *)
(* General lemmas on the way:                                                *)
(*   POISSON_PROGRESSION_PERIODIC_CONG, _PERIODIC_BOUND: a function on the   *)
(*     integers with the period N depends on its argument modulo N only,     *)
(*     and for N > 0 its norm is at most the sum of the norms of its values  *)
(*     at 0, ..., N - 1; POISSON_PROGRESSION_TRANSFORM_BOUND: the same bound *)
(*     for the finite Fourier transform.                                     *)
(*   POISSON_PROGRESSION_BOUNDED_MUL: the product of a summable complex      *)
(*     family and a bounded one is summable.                                 *)
(*   POISSON_PROGRESSION_CLASSES: for N > 0 the sum of a summable family f   *)
(*     over the integers is the sum over j = 0, ..., N - 1 of the sums of    *)
(*     the f(j + N n) over the integers n.                                   *)
(*   POISSON_PROGRESSION_WEIGHT: so the sum of the W(c) f(c), W of period N, *)
(*     is the sum over j of W(j) times the sum of f over the class of j.     *)
(*   POISSON_PROGRESSION_DUAL: if the sum of f over the class of each j is   *)
(*     c times a sum over k of a(k) e_j(k), then the sum of the W(c) f(c) is *)
(*     c times the sum over k of (sum_j W(j) e_j(k)) a(k).                   *)
(*   POISSON_PROGRESSION_POWER_SUMMABLE: the family                          *)
(*     n |-> u_n^k exp(-t u_n^2) is summable over the integers.              *)
(*   POISSON_PROGRESSION_LATTICE: the case N = 1, W = 1 of                   *)
(*     POISSON_PROGRESSION_GEN, Poisson summation for a Gaussian times a     *)
(*     polynomial of degree at most 2 over the shifted and scaled lattice of *)
(*     the u_n:                                                              *)
(*       sum_{n in Z} (c0 + c1 u_n + c2 u_n^2) exp(-t u_n^2) =               *)
(*       y sqrt(pi / t) *                                                    *)
(*       sum_{k in Z} (c0 + c2 (1 / (2 t) - pi^2 (k y)^2 / t^2)              *)
(*                        - i c1 pi (k y) / t)                               *)
(*                    exp(-pi^2 (k y)^2 / t) exp(2 pi i k x),                *)
(*     with the summability of the two families.                             *)
(*                                                                           *)
(* Method. POISSON_PROGRESSION_LATTICE is the transformation formula of the  *)
(* theta function with real characteristics and a polynomial factor of       *)
(* degree at most 2, THETA_CHAR_INVERSION_REAL of                            *)
(* Modular/theta_characteristics.ml, at T = t / (pi y^2), s = x, w = 0. The  *)
(* class of j modulo N is the image of the integers under n |-> j + N n,     *)
(* and there u_c = ((x + j) / N + n) / (y / N): so the sum over the class is *)
(* a sum over a lattice with the shift (x + j) / N and the scale y / N, and  *)
(* its dual sum has the terms of the dual sum above with exp(2 pi i n j / N) *)
(* in the place of What(n). The weight is constant on the class, and the     *)
(* finite sum over the classes is taken into the dual sum, where it collects *)
(* the W(j) exp(2 pi i n j / N) to What(n).                                  *)
(*                                                                           *)
(* Sources: H. Iwaniec and E. Kowalski, Analytic Number Theory, chapter 4    *)
(* (summation formulas), for Poisson summation in arithmetic progressions;   *)
(* G. Shimura, On modular forms of half integral weight (Annals of           *)
(* Mathematics 97, 1973), for theta series with a periodic weight and a      *)
(* polynomial factor; S. Kudla and J. Millson, The theta correspondence and  *)
(* harmonic forms I (Mathematische Annalen 274, 1986), for the function of   *)
(* POISSON_PROGRESSION_KM.                                                   *)
(* ========================================================================= *)
(* Pruned for this repository: 13 of the 14 theorems of this file are kept.  *)

needs "Modular/theta_classes.ml";;
needs "Modular/theta_characteristics.ml";;
needs "Modular/weil_representation.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Functions on the integers with a period N: they depend on the argument    *)
(* modulo N only and are bounded; the finite Fourier transform is bounded.   *)
(* ------------------------------------------------------------------------- *)

let POISSON_PROGRESSION_PERIODIC_CONG = prove
 (`!N (W:int->A).
        (!c. W(c + &N) = W c)
        ==> !c c'. (c == c') (mod &N) ==> W c = W c'`,
  MATCH_ACCEPT_TAC DWEIL_PERIODIC_CONG);;

let POISSON_PROGRESSION_PERIODIC_BOUND = prove
 (`!N (W:int->real^M).
        ~(N = 0) /\ (!c. W(c + &N) = W c)
        ==> !c. norm(W c) <= sum (0..N-1) (\j. norm(W(&j)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(W:int->real^M) c = W(&(num_of_int(c rem &N)))`
  SUBST1_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o
      MATCH_MP POISSON_PROGRESSION_PERIODIC_CONG) THEN
    ASM_SIMP_TAC[INT_OF_NUM_OF_INT_REM; INT_CONG_RREM] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`{num_of_int(c rem &N)}`; `0..N-1`; `\j. norm((W:int->real^M)(&j))`]
   SUM_SUBSET_SIMPLE) THEN
  REWRITE_TAC[SUM_SING; FINITE_NUMSEG; NORM_POS_LE] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[SING_SUBSET; IN_NUMSEG; LE_0] THEN
  ASM_SMT_TAC[]);;

let POISSON_PROGRESSION_TRANSFORM_BOUND = prove
 (`!N (W:int->complex) r.
        norm(vsum (0..N-1)
               (\j. W(&j) * cexp(Cx(&2) * Cx pi * ii * Cx(r j)))) <=
        sum (0..N-1) (\j. norm(W(&j)))`,
  ASM_SMT_TAC[VSUM_NORM_LE; FINITE_NUMSEG; COMPLEX_NORM_MUL; NORM_CEXP;
    RE_MUL_CX; RE_MUL_II; IM_CX; REAL_EXP_0]);;

(* ------------------------------------------------------------------------- *)
(* Families over the integers: a bounded factor, the sum over the residue    *)
(* classes modulo N, and the sum with a weight of period N.                  *)
(* ------------------------------------------------------------------------- *)

let POISSON_PROGRESSION_BOUNDED_MUL = prove
 (`!(s:A->bool) (b:A->complex) g B.
        family_summable s g /\ (!x. x IN s ==> norm(b x) <= B)
        ==> family_summable s (\x. b x * g x)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUMMABLE_COMPARISON THEN
  EXISTS_TAC `\x:A. B * norm((g:A->complex) x)` THEN
  ASM_SIMP_TAC[LIFT_CMUL; FAMILY_SUMMABLE_CMUL; FAMILY_SUMMABLE_NORM;
               COMPLEX_NORM_MUL; REAL_LE_RMUL; NORM_POS_LE]);;

let POISSON_PROGRESSION_CLASSES = prove
 (`!N (f:int->real^M).
        ~(N = 0) /\ family_summable (:int) f
        ==> (!j. family_summable (:int) (\n. f(&j + &N * n))) /\
            family_sum (:int) f =
            vsum (0..N-1) (\j. family_sum (:int) (\n. f(&j + &N * n)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!j. {n:int | (n == &j) (mod &N)} = IMAGE (\n. &j + &N * n) (:int)`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE; IN_UNIV] THEN
    ASM_SMT_TAC[INT_CONG; int_divides];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [X_GEN_TAC `j:num` THEN
    MP_TAC(ISPECL [`\n:int. &j + &N * n`; `(:int)`; `f:int->real^M`]
      FAMILY_SUMMABLE_REINDEX) THEN
    ASM_SIMP_TAC[o_DEF; INT_EQ_ADD_LCANCEL; INT_EQ_MUL_LCANCEL;
      INT_OF_NUM_EQ] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_MESON_TAC[FAMILY_SUMMABLE_SUBSET; SUBSET_UNIV];
    DISCH_TAC THEN MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
    ASM_SMT_TAC[FAMILY_SUMS_INT_RESIDUES; FAMILY_SUMS_REINDEX; o_DEF;
      FAMILY_SUMS_FAMILY_SUM; INT_EQ_ADD_LCANCEL; INT_EQ_MUL_LCANCEL]]);;

let POISSON_PROGRESSION_WEIGHT = prove
 (`!N (W:int->complex) f.
        ~(N = 0) /\ (!c. W(c + &N) = W c) /\ family_summable (:int) f
        ==> family_summable (:int) (\c. W c * f c) /\
            family_sum (:int) (\c. W c * f c) =
            vsum (0..N-1)
                 (\j. W(&j) * family_sum (:int) (\n. f(&j + &N * n)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC POISSON_PROGRESSION_BOUNDED_MUL THEN
    EXISTS_TAC `sum (0..N-1) (\j. norm((W:int->complex)(&j)))` THEN
    ASM_SIMP_TAC[POISSON_PROGRESSION_PERIODIC_BOUND];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`N:num`; `\c:int. (W:int->complex) c * f c`]
    POISSON_PROGRESSION_CLASSES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `!n. (W:int->complex)(&j + &N * n) = W(&j)`
   (fun th -> REWRITE_TAC[th])
  THENL
   [GEN_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o
      MATCH_MP POISSON_PROGRESSION_PERIODIC_CONG) THEN
    CONV_TAC INTEGER_RULE;
    ASM_SIMP_TAC[FAMILY_SUM_COMPLEX_LMUL; POISSON_PROGRESSION_CLASSES]]);;

(* ------------------------------------------------------------------------- *)
(* The dual form of a sum with a periodic weight: if the sum of f over each  *)
(* residue class has a dual expansion with the terms a(k) e_j(k), then the   *)
(* sum with the weight W has the dual expansion whose terms are a(k) times   *)
(* the finite sums of the W(j) e_j(k).                                       *)
(* ------------------------------------------------------------------------- *)

let POISSON_PROGRESSION_DUAL = prove
 (`!N (W:int->complex) f c a e.
        ~(N = 0) /\ (!x. W(x + &N) = W x) /\
        family_summable (:int) f /\
        (!j. j < N
             ==> family_summable (:int) (\k. a k * e j k) /\
                 family_sum (:int) (\n. f(&j + &N * n)) =
                 c * family_sum (:int) (\k. a k * e j k))
        ==> family_sum (:int) (\x. W x * f x) =
            c * family_sum (:int)
                  (\k. vsum (0..N-1) (\j. W(&j) * e j k) * a k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL POISSON_PROGRESSION_WEIGHT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `(\k:int. vsum (0..N-1) (\j. (W:int->complex)(&j) * e j k) * a k) =
    (\k. vsum (0..N-1) (\j. W(&j) * a k * e j k))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `k:int` THEN
    SIMP_TAC[GSYM VSUM_COMPLEX_RMUL; FINITE_NUMSEG] THEN
    MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`(:int)`; `0..N-1`;
                 `\j k:int. (W:int->complex)(&j) * a k * e j k`]
    FAMILY_SUM_VSUM) THEN
  REWRITE_TAC[FINITE_NUMSEG] THEN ANTS_TAC THENL
   [X_GEN_TAC `j:num` THEN REWRITE_TAC[IN_NUMSEG; LE_0] THEN DISCH_TAC THEN
    MATCH_MP_TAC FAMILY_SUMMABLE_COMPLEX_LMUL THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:num` THEN
  REWRITE_TAC[IN_NUMSEG; LE_0] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  ASM_SIMP_TAC[FAMILY_SUM_COMPLEX_LMUL] THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* Gaussians over a shifted and scaled lattice: the family of the            *)
(* u_n^k exp(-t u_n^2), u_n = (x + n) / y, is summable for every k.          *)
(* ------------------------------------------------------------------------- *)

let POISSON_PROGRESSION_POWER_SUMMABLE = prove
 (`!t x y k.
        &0 < t /\ &0 < y
        ==> family_summable (:int)
              (\n. Cx(((x + real_of_int n) / y) pow k *
                      exp(--(t * ((x + real_of_int n) / y) pow 2))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`ii * Cx(t / (pi * y pow 2))`; `Cx x`; `Cx(&0)`; `k:num`]
   THETA_CHAR_SUMMABLE) THEN
  REWRITE_TAC[IM_MUL_II; RE_CX] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_DIV; REAL_LT_MUL; REAL_POW_LT; PI_POS];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `Cx(inv y pow k)` o
    MATCH_MP FAMILY_SUMMABLE_COMPLEX_LMUL) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] FAMILY_SUMMABLE_EQ) THEN
  X_GEN_TAC `n:int` THEN DISCH_TAC THEN
  REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_ADD_RID; GSYM CX_ADD;
              GSYM CX_POW] THEN
  SUBGOAL_THEN
   `Cx pi * ii * (ii * Cx(t / (pi * y pow 2))) *
    Cx((real_of_int n + x) pow 2) =
    Cx(--(t * ((x + real_of_int n) / y) pow 2))`
  SUBST1_TAC THENL
   [SUBGOAL_THEN
     `t * ((x + real_of_int n) / y) pow 2 =
      pi * t / (pi * y pow 2) * (real_of_int n + x) pow 2`
    SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < y` THEN MP_TAC PI_POS THEN CONV_TAC REAL_FIELD;
      REWRITE_TAC[CX_NEG; CX_MUL] THEN MP_TAC COMPLEX_POW_II_2 THEN
      CONV_TAC COMPLEX_RING];
    ASM_SMT_TAC[CX_EXP; CX_MUL; REAL_POW_MUL; real_div]]);;

(* ------------------------------------------------------------------------- *)
(* Poisson summation for a Gaussian times a polynomial of degree at most 2   *)
(* over the lattice of the u_n = (x + n) / y: the inversion formula of the   *)
(* theta function with characteristics at T = t / (pi y^2), s = x, w = 0.    *)
(* ------------------------------------------------------------------------- *)

let POISSON_PROGRESSION_LATTICE = prove
 (`!t x y c0 c1 c2.
        &0 < t /\ &0 < y
        ==> family_summable (:int)
              (\n. Cx((c0 + c1 * ((x + real_of_int n) / y) +
                       c2 * ((x + real_of_int n) / y) pow 2) *
                      exp(--(t * ((x + real_of_int n) / y) pow 2)))) /\
            family_summable (:int)
              (\k. (Cx(c0 + c2 * (inv(&2 * t) -
                                  pi pow 2 * (real_of_int k * y) pow 2 /
                                  t pow 2)) -
                    ii * Cx(c1 * pi * (real_of_int k * y) / t)) *
                   Cx(exp(--(pi pow 2 * (real_of_int k * y) pow 2 / t))) *
                   cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int k * x))) /\
            family_sum (:int)
              (\n. Cx((c0 + c1 * ((x + real_of_int n) / y) +
                       c2 * ((x + real_of_int n) / y) pow 2) *
                      exp(--(t * ((x + real_of_int n) / y) pow 2)))) =
            Cx(y * sqrt(pi / t)) *
            family_sum (:int)
              (\k. (Cx(c0 + c2 * (inv(&2 * t) -
                                  pi pow 2 * (real_of_int k * y) pow 2 /
                                  t pow 2)) -
                    ii * Cx(c1 * pi * (real_of_int k * y) / t)) *
                   Cx(exp(--(pi pow 2 * (real_of_int k * y) pow 2 / t))) *
                   cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int k * x)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < t / (pi * y pow 2)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_DIV; REAL_LT_MUL; REAL_POW_LT; PI_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\n. Cx((c0 + c1 * ((x + real_of_int n) / y) +
             c2 * ((x + real_of_int n) / y) pow 2) *
            exp(--(t * ((x + real_of_int n) / y) pow 2)))) =
    (\n. Cx((c0 + c1 / y * (real_of_int n + x) +
             c2 / y pow 2 * (real_of_int n + x) pow 2) *
            exp(--(pi * t / (pi * y pow 2) * (real_of_int n + x) pow 2))) *
         cexp(Cx(&2) * Cx pi * ii * Cx((real_of_int n + x) * &0)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `n:int` THEN
    REWRITE_TAC[REAL_MUL_RZERO; COMPLEX_MUL_RZERO; CEXP_0;
                COMPLEX_MUL_RID] THEN
    AP_TERM_TAC THEN BINOP_TAC THENL
     [UNDISCH_TAC `&0 < y` THEN CONV_TAC REAL_FIELD;
      AP_TERM_TAC THEN AP_TERM_TAC THEN
      UNDISCH_TAC `&0 < y` THEN MP_TAC PI_POS THEN CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\k. (Cx(c0 + c2 * (inv(&2 * t) -
                        pi pow 2 * (real_of_int k * y) pow 2 / t pow 2)) -
          ii * Cx(c1 * pi * (real_of_int k * y) / t)) *
         Cx(exp(--(pi pow 2 * (real_of_int k * y) pow 2 / t))) *
         cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int k * x))) =
    (\k. (Cx(c0 + c2 / y pow 2 *
                  (inv(&2 * pi * t / (pi * y pow 2)) -
                   (real_of_int k - &0) pow 2 /
                   (t / (pi * y pow 2)) pow 2)) -
          ii * Cx(c1 / y * (real_of_int k - &0) / (t / (pi * y pow 2)))) *
         Cx(exp(--(pi * (real_of_int k - &0) pow 2 /
                   (t / (pi * y pow 2))))) *
         cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int k * x)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `k:int` THEN
    REWRITE_TAC[REAL_SUB_RZERO] THEN BINOP_TAC THENL
     [BINOP_TAC THENL
       [AP_TERM_TAC THEN
        UNDISCH_TAC `&0 < y` THEN UNDISCH_TAC `&0 < t` THEN
        MP_TAC PI_POS THEN CONV_TAC REAL_FIELD;
        AP_TERM_TAC THEN AP_TERM_TAC THEN
        MP_TAC PI_POS THEN CONV_TAC REAL_FIELD];
      AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
      MP_TAC PI_POS THEN CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `y * sqrt(pi / t) = inv(sqrt(t / (pi * y pow 2)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM SQRT_INV] THEN
    SUBGOAL_THEN `inv(t / (pi * y pow 2)) = y pow 2 * pi / t`
    SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < y` THEN UNDISCH_TAC `&0 < t` THEN
      MP_TAC PI_POS THEN CONV_TAC REAL_FIELD;
      ASM_SIMP_TAC[SQRT_MUL; POW_2_SQRT; REAL_LT_IMP_LE]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[THETA_CHAR_REAL_SUMMABLE; THETA_CHAR_REAL_DUAL_SUMMABLE;
               THETA_CHAR_INVERSION_REAL]);;

(* ------------------------------------------------------------------------- *)
(* The progression with a weight of period N: summability for every power.   *)
(* ------------------------------------------------------------------------- *)

let POISSON_PROGRESSION_SUMMABLE = prove
 (`!N t x y (W:int->complex) k.
        ~(N = 0) /\ &0 < t /\ &0 < y /\ (!c. W(c + &N) = W c)
        ==> family_summable (:int)
              (\c. W c *
                   Cx(((x + real_of_int c) / y) pow k *
                      exp(--(t * ((x + real_of_int c) / y) pow 2)))) /\
            family_summable (:int)
              (\n. vsum (0..N-1)
                        (\j. W(&j:int) *
                             cexp(Cx(&2) * Cx pi * ii *
                                  Cx(real_of_int n * &j / &N))) *
                   Cx((real_of_int n * y / &N) pow k *
                      exp(--(pi pow 2 * (real_of_int n * y / &N) pow 2 / t))) *
                   cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int n * x / &N)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC POISSON_PROGRESSION_BOUNDED_MUL THEN
    ASM_MESON_TAC[POISSON_PROGRESSION_PERIODIC_BOUND;
                  POISSON_PROGRESSION_POWER_SUMMABLE];
    ALL_TAC] THEN
  MATCH_MP_TAC FAMILY_SUMMABLE_EQ THEN
  EXISTS_TAC
   `\n. (vsum (0..N-1)
              (\j. W(&j:int) *
                   cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int n * &j / &N))) *
         cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int n * x / &N))) *
        Cx((real_of_int n * y / &N) pow k *
           exp(--(pi pow 2 * (real_of_int n * y / &N) pow 2 / t)))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MATCH_MP_TAC POISSON_PROGRESSION_BOUNDED_MUL THEN
  EXISTS_TAC `sum (0..N-1) (\j. norm((W:int->complex)(&j)))` THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL [`pi pow 2 / t`; `&0`; `&N / y`; `k:num`]
      POISSON_PROGRESSION_POWER_SUMMABLE) THEN
    ASM_SIMP_TAC[REAL_LT_DIV; REAL_POW_LT; PI_POS; REAL_OF_NUM_LT; LT_NZ] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    ASM_SMT_TAC[real_div; REAL_INV_MUL;
      REAL_INV_INV];
    ASM_SIMP_TAC[COMPLEX_NORM_MUL; NORM_CEXP; RE_MUL_CX; RE_MUL_II; IM_CX;
      REAL_NEG_0; REAL_MUL_RZERO; REAL_EXP_0; REAL_MUL_RID;
      POISSON_PROGRESSION_TRANSFORM_BOUND]]);;

(* ------------------------------------------------------------------------- *)
(* The progression with a weight of period N and a polynomial factor         *)
(* c0 + c1 u + c2 u^2: the sum over the progression is                       *)
(* (y / N) sqrt(pi / t) times the dual sum.                                  *)
(* ------------------------------------------------------------------------- *)

let POISSON_PROGRESSION_GEN = prove
 (`!N t x y (W:int->complex) c0 c1 c2.
        ~(N = 0) /\ &0 < t /\ &0 < y /\ (!c. W(c + &N) = W c)
        ==> family_sum (:int)
              (\c. W c *
                   Cx((c0 + c1 * ((x + real_of_int c) / y) +
                       c2 * ((x + real_of_int c) / y) pow 2) *
                      exp(--(t * ((x + real_of_int c) / y) pow 2)))) =
            Cx(y / &N * sqrt(pi / t)) *
            family_sum (:int)
              (\n. vsum (0..N-1)
                        (\j. W(&j:int) *
                             cexp(Cx(&2) * Cx pi * ii *
                                  Cx(real_of_int n * &j / &N))) *
                   (Cx(c0 + c2 * (inv(&2 * t) -
                                  pi pow 2 * (real_of_int n * y / &N) pow 2 /
                                  t pow 2)) -
                    ii * Cx(c1 * pi * (real_of_int n * y / &N) / t)) *
                   Cx(exp(--(pi pow 2 * (real_of_int n * y / &N) pow 2 / t))) *
                   cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int n * x / &N)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &N /\ &0 < y / &N` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_DIV; REAL_OF_NUM_LT; LT_NZ]; ALL_TAC] THEN
  MATCH_MP_TAC POISSON_PROGRESSION_DUAL THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[POISSON_PROGRESSION_LATTICE];
    ALL_TAC] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`t:real`; `(x + &j) / &N`; `y / &N`; `c0:real`; `c1:real`;
                `c2:real`] POISSON_PROGRESSION_LATTICE) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!n. ((x + &j) / &N + real_of_int n) / (y / &N) =
        (x + real_of_int(&j + &N * n)) / y`
   (fun th -> REWRITE_TAC[th])
  THENL
   [GEN_TAC THEN REWRITE_TAC[int_add_th; int_mul_th; int_of_num_th] THEN
    UNDISCH_TAC `&0 < y` THEN UNDISCH_TAC `&0 < &N` THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int k * (x + &j) / &N)) =
        cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int k * x / &N)) *
        cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int k * &j / &N))`
   (fun th -> REWRITE_TAC[th])
  THENL
   [ASM_SMT_TAC[CEXP_ADD; COMPLEX_ADD_LDISTRIB; CX_ADD];
    ALL_TAC] THEN
  SIMP_TAC[GSYM COMPLEX_MUL_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* The powers u^k, k = 0, 1, 2.                                              *)
(* ------------------------------------------------------------------------- *)

let POISSON_PROGRESSION = prove
 (`!N t x y (W:int->complex).
        ~(N = 0) /\ &0 < t /\ &0 < y /\ (!c. W(c + &N) = W c)
        ==> family_sum (:int)
              (\c. W c *
                   Cx(exp(--(t * ((x + real_of_int c) / y) pow 2)))) =
            Cx(y / &N * sqrt(pi / t)) *
            family_sum (:int)
              (\n. vsum (0..N-1)
                        (\j. W(&j:int) *
                             cexp(Cx(&2) * Cx pi * ii *
                                  Cx(real_of_int n * &j / &N))) *
                   Cx(exp(--(pi pow 2 * (real_of_int n * y / &N) pow 2 / t))) *
                   cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int n * x / &N))) /\
            family_sum (:int)
              (\c. W c *
                   Cx((x + real_of_int c) / y *
                      exp(--(t * ((x + real_of_int c) / y) pow 2)))) =
            Cx(y / &N * sqrt(pi / t)) *
            family_sum (:int)
              (\n. vsum (0..N-1)
                        (\j. W(&j:int) *
                             cexp(Cx(&2) * Cx pi * ii *
                                  Cx(real_of_int n * &j / &N))) *
                   (--ii * Cx(pi * (real_of_int n * y / &N) / t)) *
                   Cx(exp(--(pi pow 2 * (real_of_int n * y / &N) pow 2 / t))) *
                   cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int n * x / &N))) /\
            family_sum (:int)
              (\c. W c *
                   Cx(((x + real_of_int c) / y) pow 2 *
                      exp(--(t * ((x + real_of_int c) / y) pow 2)))) =
            Cx(y / &N * sqrt(pi / t)) *
            family_sum (:int)
              (\n. vsum (0..N-1)
                        (\j. W(&j:int) *
                             cexp(Cx(&2) * Cx pi * ii *
                                  Cx(real_of_int n * &j / &N))) *
                   Cx(inv(&2 * t) -
                      pi pow 2 * (real_of_int n * y / &N) pow 2 / t pow 2) *
                   Cx(exp(--(pi pow 2 * (real_of_int n * y / &N) pow 2 / t))) *
                   cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int n * x / &N)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `t:real`; `x:real`; `y:real`; `W:int->complex`]
    POISSON_PROGRESSION_GEN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    REPEAT CONJ_TAC THENL
     [MP_TAC(SPECL [`&1`; `&0`; `&0`] th);
      MP_TAC(SPECL [`&0`; `&1`; `&0`] th);
      MP_TAC(SPECL [`&0`; `&0`; `&1`] th)]) THEN
  REWRITE_TAC[REAL_MUL_LZERO; REAL_MUL_LID; REAL_ADD_LID; REAL_ADD_RID;
              COMPLEX_MUL_RZERO; COMPLEX_SUB_RZERO; COMPLEX_MUL_LID;
              COMPLEX_RING `Cx(&0) - ii * z = --ii * z`]);;

(* ------------------------------------------------------------------------- *)
(* The factor (t / pi) u^2 - 1 / (2 pi): the dual sum has the factor xi^2,   *)
(* so that its term of n = 0 vanishes.                                       *)
(* ------------------------------------------------------------------------- *)

let POISSON_PROGRESSION_KM = prove
 (`!N t x y (W:int->complex).
        ~(N = 0) /\ &0 < t /\ &0 < y /\ (!c. W(c + &N) = W c)
        ==> family_sum (:int)
              (\c. W c *
                   Cx((t / pi * ((x + real_of_int c) / y) pow 2 -
                       inv(&2 * pi)) *
                      exp(--(t * ((x + real_of_int c) / y) pow 2)))) =
            Cx(y / &N) *
            family_sum (:int)
              (\n. vsum (0..N-1)
                        (\j. W(&j:int) *
                             cexp(Cx(&2) * Cx pi * ii *
                                  Cx(real_of_int n * &j / &N))) *
                   Cx(--(pi * sqrt pi / (t * sqrt t)) *
                      (real_of_int n * y / &N) pow 2 *
                      exp(--(pi pow 2 * (real_of_int n * y / &N) pow 2 / t))) *
                   cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int n * x / &N)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`N:num`; `t:real`; `x:real`; `y:real`; `W:int->complex`;
    `--inv(&2 * pi)`; `&0`; `t / pi`] POISSON_PROGRESSION_GEN) THEN
  ASM_REWRITE_TAC[REAL_ARITH `--a + &0 * u + b = b - a`] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`N:num`; `t:real`; `x:real`; `y:real`; `W:int->complex`; `2`]
   POISSON_PROGRESSION_SUMMABLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC `Cx(--(pi / t))` (MATCH_MP FAMILY_SUM_COMPLEX_LMUL th)) THEN
    MP_TAC(SPEC `Cx(--(pi * sqrt pi / (t * sqrt t)))`
            (MATCH_MP FAMILY_SUM_COMPLEX_LMUL th))) THEN
  REWRITE_TAC[REAL_MUL_LZERO; COMPLEX_MUL_RZERO; COMPLEX_SUB_RZERO] THEN
  SUBGOAL_THEN
   `(!w a b z.
        w * Cx(--(pi * sqrt pi / (t * sqrt t)) * a * b) * z =
        Cx(--(pi * sqrt pi / (t * sqrt t))) * w * Cx(a * b) * z) /\
    (!w a e z.
        w * Cx(--inv(&2 * pi) +
               t / pi * (inv(&2 * t) - pi pow 2 * a / t pow 2)) *
        Cx e * z =
        Cx(--(pi / t)) * w * Cx(a * e) * z)`
   (fun th -> REWRITE_TAC[th])
  THENL
   [CONJ_TAC THEN REPEAT GEN_TAC THENL
     [REWRITE_TAC[CX_MUL] THEN CONV_TAC COMPLEX_RING;
      SUBGOAL_THEN
       `--inv(&2 * pi) + t / pi * (inv(&2 * t) - pi pow 2 * a / t pow 2) =
        --(pi / t) * a`
      SUBST1_TAC THENL
       [UNDISCH_TAC `&0 < t` THEN MP_TAC PI_POS THEN CONV_TAC REAL_FIELD;
        REWRITE_TAC[CX_MUL] THEN CONV_TAC COMPLEX_RING]];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[COMPLEX_MUL_ASSOC; GSYM CX_MUL] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[SQRT_DIV] THEN
  UNDISCH_TAC `&0 < t` THEN CONV_TAC REAL_FIELD);;
