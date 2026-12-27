(* ========================================================================= *)
(* The Weil representation of the discriminant form (Z/2N, x^2/4N) on the    *)
(* generators T and S, and vector valued modular forms of half-integral      *)
(* weight for it.                                                            *)
(*                                                                           *)
(* A vector is a function v:int->complex with the period 2N; the component   *)
(* with the index h is v h. With e(x) = exp(2 pi i x),                       *)
(*                                                                           *)
(*   dweil_t N v h = e(h^2 / 4N) v(h)                                        *)
(*   dweil_s N v h = e(-1/8) / sqrt(2N) *                                    *)
(*                   sum_{j = 0}^{2N - 1} e(-j h / 2N) v(j)                  *)
(*                                                                           *)
(* are the operators rho(T) and rho(S) of the Weil representation of the     *)
(* finite quadratic module Z/2N with the quadratic form x^2/4N modulo 1,     *)
(* the discriminant form of the lattice Z with the quadratic form N x^2 (or  *)
(* of any even lattice with this discriminant form; its signature b+ - b- is *)
(* congruent to 1 modulo 8), in the normalization of Borcherds. Both         *)
(* matrices are symmetric, so the transformation laws of a vector valued     *)
(* form read in components as follows.                                       *)
(*                                                                           *)
(*   dweil_automorphic N k f: f:int->complex->complex has the period 2N in   *)
(*     the index, and for z in the upper half-plane                          *)
(*       f h (z + 1)  = (T (\j. f j z)) h,                                   *)
(*       f h (-1 / z) = csqrt(z)^k (S (\j. f j z)) h                         *)
(*     with the principal square root: the two laws of a vector valued form  *)
(*     of weight k / 2 (the integer k is TWICE the weight; nothing is        *)
(*     assumed on the dependence on z).                                      *)
(*   dweil_weak_form N k f: in addition every f h is holomorphic on the      *)
(*     upper half-plane, and for some m every q^m f_h(z) is the sum of a     *)
(*     series in the powers of q = nome (&(4 * N)) z = exp(2 pi i z / 4N):   *)
(*     a weakly holomorphic form of weight k / 2, with a pole of order at    *)
(*     most m at the cusp.                                                   *)
(*                                                                           *)
(* The operators (in DWEIL_S_REFLECT, DWEIL_S_S and DWEIL_S_SHIFT_ZERO the   *)
(* vector v has the period 2N, and N > 0):                                   *)
(*   DWEIL_T_CMUL, DWEIL_S_CMUL: T and S commute with the multiplication by  *)
(*     a constant.                                                           *)
(*   DWEIL_S_REFLECT: S commutes with the reflection h |-> -h.               *)
(*   DWEIL_S_S: (S (S v))(h) = -i v(-h).                                     *)
(*   DWEIL_S_SHIFT_ZERO: if v(h + a) = c v(h) for all h and c e(-a k / 2N)   *)
(*     is not 1, then (S v)(k) = 0.                                          *)
(*                                                                           *)
(* Vectors with the two laws (z is in the upper half-plane):                 *)
(*   DWEIL_AUTOMORPHIC_TRANSLATION: f h (z + n) = e(n h^2 / 4N) f h z for    *)
(*     every integer n.                                                      *)
(*   DWEIL_AUTOMORPHIC_REFLECT, DWEIL_AUTOMORPHIC_ODD: for N > 0,            *)
(*     f (-h) z = i^(1 - k) f h z, from the law under S at z and at -1/z     *)
(*     and from DWEIL_S_S; so a vector of weight 3/2 (k = 3) is odd in the   *)
(*     index, and one of weight 1/2 is even.                                 *)
(*   DWEIL_AUTOMORPHIC_S_T_S: for N > 0, the operators S T S and             *)
(*     T^-1 S T^-1 agree on the vector (f h z)_h. No Gauss sum enters: the   *)
(*     point -z / (z - 1) is the image of z under S T S and under            *)
(*     T^-1 S T^-1, the value of f there is computed in the two ways, and    *)
(*     the automorphy factors agree by DWEIL_CSQRT_INV_ADD.                  *)
(*   DWEIL_WEAK_FORM_SERIES: a vector with the two laws whose components     *)
(*     have expansions                                                       *)
(*       f h z = p(h) e(-m z / 4N) + sum_{d >= 1} c(h,d) e(d z / 4N)         *)
(*     is a weakly holomorphic form.                                         *)
(*                                                                           *)
(* General lemmas on the way:                                                *)
(*   DWEIL_CEXP_ADD, DWEIL_CEXP_NEG, DWEIL_CEXP_0, DWEIL_CEXP_CONG,          *)
(*   DWEIL_CEXP_EQ_1: the additive characters a |-> e(a / n) of the integers *)
(*     are multiplicative, depend on a modulo n only, and for n > 0 take the *)
(*     value 1 exactly at the multiples of n.                                *)
(*   DWEIL_CEXP_ORTHOGONALITY: for n > 0 the sum of the e(j m / n) over      *)
(*     j = 0, ..., n - 1 is n if n divides m and 0 otherwise.                *)
(*   DWEIL_PERIODIC_CONG: a function on the integers with the period n has   *)
(*     equal values at arguments congruent modulo n.                         *)
(*   DWEIL_VSUM_RESIDUES, DWEIL_VSUM_SHIFT, DWEIL_VSUM_REFLECT: for n > 0    *)
(*     the sum of a function f with the period n over g(0), ..., g(n - 1) is *)
(*     the sum of f over 0, ..., n - 1 if the g(j) are pairwise incongruent  *)
(*     modulo n, in particular for g(j) = j + a and for g(j) = -j.           *)
(*   DWEIL_VSUM_SHIFT_EQ_0: if moreover f(x + a) = c f(x) for all x with a   *)
(*     constant c other than 1, this sum is 0.                               *)
(*   DWEIL_FOURIER_INVERSION: Fourier inversion on Z/n, for v with the       *)
(*     period n > 0:                                                         *)
(*       sum_{j = 0}^{n - 1} e(j h / n) sum_{i = 0}^{n - 1} e(-i j / n) v(i) *)
(*       = n v(h).                                                           *)
(*   DWEIL_CSQRT_QUADRANT, DWEIL_CSQRT_NEG_INV, DWEIL_CSQRT_INV_ADD: for z   *)
(*     in the upper half-plane csqrt z has positive real and imaginary       *)
(*     parts, csqrt(-1/z) csqrt(z) = i and                                   *)
(*     csqrt(1 - 1/z) csqrt(z) = csqrt(z - 1).                               *)
(*                                                                           *)
(* Sources: R. E. Borcherds, Automorphic forms with singularities on         *)
(* Grassmannians (Inventiones mathematicae 132, 1998), section 4, for the    *)
(* Weil representation of a discriminant form, its formulas on T and S, and  *)
(* vector valued modular forms; M. Eichler and D. Zagier, The Theory of      *)
(* Jacobi Forms (Progress in Mathematics 55, 1985), section 5, for the       *)
(* module Z/2N, where the theta series of the classes modulo 2N transform by *)
(* these two operators.                                                      *)
(* ========================================================================= *)
(* Pruned for this repository: 34 of the 49 theorems of this file are kept.  *)

needs "Modular/modular_group.ml";;
needs "Multivariate/periodic_holomorphic.ml";;
needs "Algebra/matrix_modules.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The operators T and S, vectors with the two transformation laws, and      *)
(* weakly holomorphic forms.                                                 *)
(* ------------------------------------------------------------------------- *)

let dweil_t = new_definition
 `dweil_t (N:num) (v:int->complex) (h:int) =
        cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int(h pow 2) / &(4 * N))) *
        v h`;;

let dweil_s = new_definition
 `dweil_s (N:num) (v:int->complex) (h:int) =
        cexp(--(Cx pi * ii / Cx(&4))) / Cx(sqrt(&(2 * N))) *
        vsum (0..2 * N - 1)
             (\j. cexp(--(Cx(&2) * Cx pi * ii *
                          Cx(real_of_int(&j * h) / &(2 * N)))) *
                  v(&j:int))`;;

let dweil_automorphic = new_definition
 `dweil_automorphic (N:num) (k:int) (f:int->complex->complex) <=>
        (!h. f(h + &(2 * N)) = f h) /\
        (!h z. z IN upper_halfplane
               ==> f h (z + Cx(&1)) = dweil_t N (\j. f j z) h) /\
        (!h z. z IN upper_halfplane
               ==> f h (--inv z) =
                   complex_zpow (csqrt z) k * dweil_s N (\j. f j z) h)`;;

let dweil_weak_form = new_definition
 `dweil_weak_form (N:num) (k:int) (f:int->complex->complex) <=>
        dweil_automorphic N k f /\
        (!h. f h holomorphic_on upper_halfplane) /\
        ?(m:num) (a:int->num->complex).
            !h z. z IN upper_halfplane
                  ==> ((\n. a h n * nome (&(4 * N)) z pow n) sums
                       nome (&(4 * N)) z pow m * f h z) (from 0)`;;

(* ------------------------------------------------------------------------- *)
(* The additive characters a |-> exp(2 pi i a / n) of the integers.          *)
(* ------------------------------------------------------------------------- *)

let DWEIL_CEXP_ADD = prove
 (`!n a b. cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int(a + b) / &n)) =
           cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int a / &n)) *
           cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int b / &n))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM CEXP_ADD] THEN AP_TERM_TAC THEN
  REWRITE_TAC[int_add_th; real_div; REAL_ADD_RDISTRIB; CX_ADD] THEN
  CONV_TAC COMPLEX_RING);;

let DWEIL_CEXP_NEG = prove
 (`!n a. cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int(--a) / &n)) =
         cexp(--(Cx(&2) * Cx pi * ii * Cx(real_of_int a / &n)))`,
  REPEAT GEN_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[int_neg_th; real_div; REAL_MUL_LNEG; CX_NEG] THEN
  CONV_TAC COMPLEX_RING);;

let DWEIL_CEXP_0 = prove
 (`!n. cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int(&0) / &n)) = Cx(&1)`,
  REWRITE_TAC[int_of_num_th; real_div; REAL_MUL_LZERO; COMPLEX_MUL_RZERO;
              CEXP_0]);;

let DWEIL_CEXP_CONG = prove
 (`!n a b. (a == b) (mod &n)
           ==> cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int a / &n)) =
               cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int b / &n))`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `n = 0` THEN
  ASM_SIMP_TAC[INT_CONG_MOD_0] THEN
  REWRITE_TAC[int_congruent; CEXP_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:int` (SUBST1_TAC o MATCH_MP (INT_ARITH
   `a - b:int = n * d ==> a = b + n * d`))) THEN
  EXISTS_TAC `real_of_int d` THEN
  REWRITE_TAC[INTEGER_REAL_OF_INT; int_add_th; int_mul_th; int_of_num_th;
              CX_ADD; CX_MUL; CX_DIV] THEN
  UNDISCH_TAC `~(n = 0)` THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM CX_INJ] THEN
  CONV_TAC COMPLEX_FIELD);;

let DWEIL_CEXP_EQ_1 = prove
 (`!n a. ~(n = 0)
         ==> (cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int a / &n)) = Cx(&1) <=>
              (&n:int) divides a)`,
  ASM_SMT_TAC[DWEIL_CEXP_CONG; INT_REM_MOD_SELF; COMPLEX_ROOT_UNITY_EQ_1;
    int_of_num_th; num_divides; INT_OF_NUM_OF_INT_REM; INT_REM_EQ_0;
    INT_REM_REM]);;

(* ------------------------------------------------------------------------- *)
(* The orthogonality relation: the sum of exp(2 pi i j m / n) over           *)
(* j = 0, ..., n - 1 is n if n divides m and 0 otherwise.                    *)
(* ------------------------------------------------------------------------- *)

let DWEIL_CEXP_ORTHOGONALITY = prove
 (`!n m. ~(n = 0)
         ==> vsum (0..n - 1)
                  (\j. cexp(Cx(&2) * Cx pi * ii *
                            Cx(real_of_int(&j * m) / &n))) =
             if (&n:int) divides m then Cx(&n) else Cx(&0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `num_of_int(m rem &n)`] VSUM_COMPLEX_ROOT_UNITY) THEN
  ASM_SIMP_TAC[NUMSEG_LT; num_divides; INT_OF_NUM_OF_INT_REM;
               GSYM INT_REM_EQ_0; INT_REM_REM] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC VSUM_EQ THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN REWRITE_TAC[GSYM CEXP_N] THEN
  TRANS_TAC EQ_TRANS
   `cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int(&j * m rem &n) / &n))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC DWEIL_CEXP_CONG THEN
    MP_TAC(SPECL [`m:int`; `&n:int`] INT_REM_MOD_SELF) THEN
    CONV_TAC INTEGER_RULE;
    AP_TERM_TAC THEN
    ASM_SIMP_TAC[GSYM int_of_num_th; INT_OF_NUM_OF_INT_REM] THEN
    REWRITE_TAC[int_mul_th; int_of_num_th; CX_MUL; CX_DIV; complex_div] THEN
    CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* Functions on the integers with the period n, and their sums over          *)
(* complete systems of residues modulo n.                                    *)
(* ------------------------------------------------------------------------- *)

let DWEIL_PERIODIC_CONG = prove
 (`!n (f:int->A).
        (!x. f(x + &n) = f x)
        ==> !x y. (x == y) (mod &n) ==> f x = f y`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `!k x. (f:int->A)(x + &n * &k) = f x` ASSUME_TAC THENL
   [INDUCT_TAC THEN
    REWRITE_TAC[INT_MUL_RZERO; INT_ADD_RID; GSYM INT_OF_NUM_SUC] THEN
    ASM_REWRITE_TAC[INT_ARITH `x + n * (k + &1):int = (x + n * k) + n`];
    ALL_TAC] THEN
  REWRITE_TAC[INT_CONG; int_divides] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `d:int` MP_TAC) THEN
  DISJ_CASES_THEN (X_CHOOSE_THEN `k:num` SUBST1_TAC)
   (SPEC `d:int` INT_IMAGE) THEN
  ASM_SMT_TAC[]);;

let DWEIL_VSUM_RESIDUES = prove
 (`!n (f:int->real^M) (g:num->int).
        ~(n = 0) /\ (!x. f(x + &n) = f x) /\
        (!i j. i < n /\ j < n /\ (g i == g j) (mod &n) ==> i = j)
        ==> vsum (0..n - 1) (\j. f(g j)) = vsum (0..n - 1) (\j. f(&j))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!j. &0 <= (g:num->int) j rem &n /\ g j rem &n < &n`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. (f:int->real^M)(g j) = f(&(num_of_int((g:num->int) j rem &n)))`
   (fun th -> ONCE_REWRITE_TAC[th])
  THENL
   [GEN_TAC THEN ASM_SIMP_TAC[INT_OF_NUM_OF_INT] THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP DWEIL_PERIODIC_CONG) THEN
    ONCE_REWRITE_TAC[INT_CONG_SYM] THEN REWRITE_TAC[INT_REM_MOD_SELF];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\j. (f:int->real^M)(&j)`;
    `\j. num_of_int((g:num->int) j rem &n)`; `0..n - 1`]
   VSUM_INJECTION) THEN
  REWRITE_TAC[o_DEF; FINITE_NUMSEG; IN_NUMSEG; LE_0] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  SUBGOAL_THEN `!i. i <= n - 1 <=> i < n` (fun th -> REWRITE_TAC[th]) THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[];
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[INT_REM_EQ]]);;

let DWEIL_VSUM_SHIFT = prove
 (`!n (f:int->real^M) a.
        ~(n = 0) /\ (!x. f(x + &n) = f x)
        ==> vsum (0..n - 1) (\j. f(&j + a)) = vsum (0..n - 1) (\j. f(&j))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC DWEIL_VSUM_RESIDUES THEN ASM_SMT_TAC[INT_CONG_IMP_EQ]);;

let DWEIL_VSUM_REFLECT = prove
 (`!n (f:int->real^M).
        ~(n = 0) /\ (!x. f(x + &n) = f x)
        ==> vsum (0..n - 1) (\j. f(-- &j)) = vsum (0..n - 1) (\j. f(&j))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC DWEIL_VSUM_RESIDUES THEN ASM_SMT_TAC[INT_CONG_IMP_EQ]);;

let DWEIL_VSUM_SHIFT_EQ_0 = prove
 (`!n (f:int->complex) a c.
        ~(n = 0) /\ (!x. f(x + &n) = f x) /\ (!x. f(x + a) = c * f x) /\
        ~(c = Cx(&1))
        ==> vsum (0..n - 1) (\j. f(&j)) = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`n:num`; `f:int->complex`; `a:int`] DWEIL_VSUM_SHIFT) THEN
  ASM_SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
  UNDISCH_TAC `~(c = Cx(&1))` THEN CONV_TAC COMPLEX_RING);;

let DWEIL_FOURIER_INVERSION_LEMMA_1 = prove
 (`!n a b z.
      cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int a / &n)) *
      cexp(--(Cx(&2) * Cx pi * ii * Cx(real_of_int b / &n))) * z =
      cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int(a - b) / &n)) * z`,
  REWRITE_TAC[INT_SUB; DWEIL_CEXP_ADD; DWEIL_CEXP_NEG] THEN
  REWRITE_TAC[COMPLEX_MUL_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* Fourier inversion on the integers modulo n.                               *)
(* ------------------------------------------------------------------------- *)

let DWEIL_FOURIER_INVERSION = prove
 (`!n (v:int->complex) h.
        ~(n = 0) /\ (!x. v(x + &n) = v x)
        ==> vsum (0..n - 1)
                 (\j. cexp(Cx(&2) * Cx pi * ii *
                           Cx(real_of_int(&j * h) / &n)) *
                      vsum (0..n - 1)
                           (\i. cexp(--(Cx(&2) * Cx pi * ii *
                                        Cx(real_of_int(&i * &j) / &n))) *
                                v(&i))) =
            Cx(&n) * v h`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
  ONCE_REWRITE_TAC[VSUM_SWAP_NUMSEG] THEN
    ASM_SIMP_TAC[DWEIL_FOURIER_INVERSION_LEMMA_1;
      INT_ARITH `j * h - i * j:int = j * (h - i)`; VSUM_COMPLEX_RMUL;
      FINITE_NUMSEG; DWEIL_CEXP_ORTHOGONALITY] THEN
  ABBREV_TAC `i0 = num_of_int(h rem &n)` THEN
  SUBGOAL_THEN `&i0:int = h rem &n /\ i0 < n` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `vsum (0..n - 1) (\i. if i = i0 then Cx(&n) *
    (v:int->complex) h else vec 0)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN ASM_CASES_TAC `i:num = i0` THEN ASM_REWRITE_TAC[] THENL
     [SUBGOAL_THEN `(&n:int) divides h - h rem &n`
       (fun th -> REWRITE_TAC[th])
      THENL
       [MP_TAC(SPECL [`h:int`; `&n:int`] INT_REM_MOD_SELF) THEN
        CONV_TAC INTEGER_RULE;
        ASM_SMT_TAC[DWEIL_PERIODIC_CONG; INT_REM_MOD_SELF]];
      SUBGOAL_THEN `~((&n:int) divides h - &i)`
       (fun th -> REWRITE_TAC[th; COMPLEX_MUL_LZERO; COMPLEX_VEC_0]) THEN
      UNDISCH_TAC `~(i:num = i0)` THEN REWRITE_TAC[CONTRAPOS_THM] THEN
      DISCH_TAC THEN ASM_REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
      SUBGOAL_THEN `h rem &n = &i rem &n` SUBST1_TAC THENL
       [ASM_REWRITE_TAC[INT_REM_EQ; INT_CONG];
        CONV_TAC SYM_CONV THEN MATCH_MP_TAC INT_REM_LT THEN
        REWRITE_TAC[INT_POS; INT_OF_NUM_LT] THEN ASM_ARITH_TAC]];
    REWRITE_TAC[VSUM_DELTA; IN_NUMSEG; LE_0] THEN
    SUBGOAL_THEN `i0 <= n - 1` (fun th -> REWRITE_TAC[th]) THEN
    ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The constants of the transformation S.                                    *)
(* ------------------------------------------------------------------------- *)

let DWEIL_CEXP_PI4 = prove
 (`cexp(Cx pi * ii / Cx(&4)) pow 2 = ii`,
  REWRITE_TAC[GSYM CEXP_N] THEN
  SUBGOAL_THEN `Cx(&2) * Cx pi * ii / Cx(&4) = ii * Cx(pi / &2)`
  SUBST1_TAC THENL
   [REWRITE_TAC[CX_DIV] THEN CONV_TAC COMPLEX_FIELD; ALL_TAC] THEN
  REWRITE_TAC[CEXP_EULER; GSYM CX_SIN; GSYM CX_COS; SIN_PI2; COS_PI2] THEN
  CONV_TAC COMPLEX_RING);;

let DWEIL_SQRT_2N = prove
 (`!N. ~(N = 0)
       ==> Cx(sqrt(&(2 * N))) pow 2 = Cx(&(2 * N)) /\
           ~(Cx(sqrt(&(2 * N))) = Cx(&0))`,
  ASM_SMT_TAC[CX_POW; CX_INJ; SQRT_POW_2]);;

(* ------------------------------------------------------------------------- *)
(* The operators T and S commute with the multiplication by a constant.      *)
(* ------------------------------------------------------------------------- *)

let DWEIL_T_CMUL = prove
 (`!N c v h. dweil_t N (\j. c * v j) h = c * dweil_t N v h`,
  REWRITE_TAC[dweil_t] THEN CONV_TAC COMPLEX_RING);;

let DWEIL_S_CMUL = prove
 (`!N c v h. dweil_s N (\j. c * v j) h = c * dweil_s N v h`,
  REPEAT GEN_TAC THEN SIMP_TAC[dweil_s; GSYM VSUM_COMPLEX_LMUL;
    FINITE_NUMSEG] THEN
  MATCH_MP_TAC VSUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* S commutes with the reflection h |-> -h, and its square is -i times the   *)
(* reflection.                                                               *)
(* ------------------------------------------------------------------------- *)

let DWEIL_S_REFLECT = prove
 (`!N v h. ~(N = 0) /\ (!h. v(h + &(2 * N)) = v h)
           ==> dweil_s N (\j. v(--j)) h = dweil_s N v (--h)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[dweil_s] THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL
   [`2 * N`;
    `\x:int. cexp(--(Cx(&2) * Cx pi * ii *
                     Cx(real_of_int(x * --h) / &(2 * N)))) * v x`]
   DWEIL_VSUM_REFLECT) THEN
  REWRITE_TAC[INT_NEG_MUL2] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[MULT_EQ_0; ARITH_EQ] THEN X_GEN_TAC `x:int` THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[GSYM DWEIL_CEXP_NEG] THEN
  MATCH_MP_TAC DWEIL_CEXP_CONG THEN CONV_TAC INTEGER_RULE);;

let DWEIL_S_S = prove
 (`!N v h. ~(N = 0) /\ (!h. v(h + &(2 * N)) = v h)
           ==> dweil_s N (dweil_s N v) h = --ii * v(--h)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`2 * N`; `v:int->complex`; `--h:int`]
    DWEIL_FOURIER_INVERSION) THEN
  ASM_REWRITE_TAC[MULT_EQ_0; ARITH_EQ; INT_MUL_RNEG; DWEIL_CEXP_NEG] THEN
  DISCH_TAC THEN REWRITE_TAC[dweil_s] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV o ABS_CONV)
   [COMPLEX_RING `a * k * s:complex = k * a * s`] THEN
  ASM_SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
  MP_TAC(SPEC `N:num` DWEIL_SQRT_2N) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC DWEIL_CEXP_PI4 THEN REWRITE_TAC[CEXP_NEG] THEN
  MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* A vanishing criterion: if v(h + a) = e v(h) for all h and the number      *)
(* e exp(-2 pi i a k / 2N) is not 1, then (S v)(k) = 0.                      *)
(* ------------------------------------------------------------------------- *)

let DWEIL_S_SHIFT_ZERO = prove
 (`!N v a e k.
      ~(N = 0) /\ (!h. v(h + &(2 * N)) = v h) /\
      (!h. v(h + a) = e * v h) /\
      ~(e * cexp(--(Cx(&2) * Cx pi * ii *
                    Cx(real_of_int(a * k) / &(2 * N)))) = Cx(&1))
      ==> dweil_s N v k = Cx(&0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[dweil_s] THEN
  MP_TAC(ISPECL
   [`2 * N`;
    `\x:int. cexp(--(Cx(&2) * Cx pi * ii *
                     Cx(real_of_int(x * k) / &(2 * N)))) * v x`;
    `a:int`;
    `e * cexp(--(Cx(&2) * Cx pi * ii *
                 Cx(real_of_int(a * k) / &(2 * N))))`]
   DWEIL_VSUM_SHIFT_EQ_0) THEN
  ASM_REWRITE_TAC[MULT_EQ_0; ARITH_EQ] THEN ANTS_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `x:int` THENL
     [AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[GSYM DWEIL_CEXP_NEG] THEN
      MATCH_MP_TAC DWEIL_CEXP_CONG THEN CONV_TAC INTEGER_RULE;
      REWRITE_TAC[GSYM DWEIL_CEXP_NEG; INT_ADD_RDISTRIB; INT_NEG_ADD;
                  DWEIL_CEXP_ADD] THEN
      CONV_TAC COMPLEX_RING];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[COMPLEX_MUL_RZERO]]);;

(* ------------------------------------------------------------------------- *)
(* Translations by integers.                                                 *)
(* ------------------------------------------------------------------------- *)

let DWEIL_AUTOMORPHIC_TRANSLATION = prove
 (`!N k f h n z.
      dweil_automorphic N k f /\ z IN upper_halfplane
      ==> f h (z + Cx(real_of_int n)) =
          cexp(Cx(&2) * Cx pi * ii *
               Cx(real_of_int(n * h pow 2) / &(4 * N))) * f h z`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[dweil_automorphic; dweil_t; IN_UPPER_HALFPLANE] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!m z. &0 < Im z
          ==> (f:int->complex->complex) h (z + Cx(&m)) =
              cexp(Cx(&2) * Cx pi * ii *
                   Cx(real_of_int(&m * h pow 2) / &(4 * N))) * f h z`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN X_GEN_TAC `w:complex` THEN DISCH_TAC THENL
     [REWRITE_TAC[COMPLEX_ADD_RID; INT_MUL_LZERO; DWEIL_CEXP_0;
                  COMPLEX_MUL_LID];
      ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUC; GSYM INT_OF_NUM_SUC; CX_ADD;
        COMPLEX_ADD_ASSOC; IM_ADD; IM_CX; REAL_ADD_RID; INT_ADD_RDISTRIB;
        INT_MUL_LID; DWEIL_CEXP_ADD] THEN
      CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  DISJ_CASES_THEN (X_CHOOSE_THEN `m:num` SUBST1_TAC)
   (SPEC `n:int` INT_IMAGE)
  THENL
   [ASM_SIMP_TAC[int_of_num_th];
    REWRITE_TAC[int_neg_th; int_of_num_th; CX_NEG; GSYM complex_sub] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`m:num`; `z - Cx(&m)`]) THEN
    ASM_REWRITE_TAC[IM_SUB; IM_CX; REAL_SUB_RZERO;
                    COMPLEX_RING `z - a + a:complex = z`] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[INT_MUL_LNEG; DWEIL_CEXP_NEG; CEXP_NEG] THEN
    MATCH_MP_TAC(COMPLEX_FIELD
     `~(c = Cx(&0)) ==> w = inv c * c * w`) THEN
    REWRITE_TAC[CEXP_NZ]]);;

(* ------------------------------------------------------------------------- *)
(* Principal square roots on the upper half-plane.                           *)
(* ------------------------------------------------------------------------- *)

let DWEIL_CSQRT_QUADRANT = prove
 (`!z. &0 < Im z ==> &0 < Re(csqrt z) /\ &0 < Im(csqrt z)`,
  ASM_SMT_TAC[CSQRT; IM_POW_2; REAL_MUL_POS_LT; RE_CSQRT]);;

let DWEIL_CSQRT_NEG_INV = prove
 (`!z. &0 < Im z ==> csqrt(--inv z) * csqrt z = ii`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP DWEIL_CSQRT_QUADRANT) THEN
  SUBGOAL_THEN `~(csqrt z = Cx(&0))` ASSUME_TAC THENL
   [ASM_SMT_TAC[RE_CX];
    ALL_TAC] THEN
  SUBGOAL_THEN `csqrt(--inv z) = ii / csqrt z` SUBST1_TAC THENL
   [MATCH_MP_TAC CSQRT_UNIQUE THEN CONJ_TAC THENL
     [MP_TAC(SPEC_ALL CSQRT) THEN
      UNDISCH_TAC `~(csqrt z = Cx(&0))` THEN
      MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_FIELD;
      ASM_SMT_TAC[RE_COMPLEX_DIV_GT_0; RE_MUL_II; IM_CNJ]];
    UNDISCH_TAC `~(csqrt z = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD]);;

let DWEIL_CSQRT_INV_ADD = prove
 (`!z. &0 < Im z
       ==> csqrt(--inv z + Cx(&1)) * csqrt z = csqrt(z - Cx(&1))`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP DWEIL_CSQRT_QUADRANT) THEN
  MP_TAC(SPEC `z - Cx(&1)` DWEIL_CSQRT_QUADRANT) THEN
  ASM_REWRITE_TAC[IM_SUB; IM_CX; REAL_SUB_RZERO] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(csqrt z = Cx(&0))` ASSUME_TAC THENL
   [ASM_SMT_TAC[RE_CX];
    ALL_TAC] THEN
  SUBGOAL_THEN `csqrt(--inv z + Cx(&1)) = csqrt(z - Cx(&1)) / csqrt z`
  SUBST1_TAC THENL
   [MATCH_MP_TAC CSQRT_UNIQUE THEN CONJ_TAC THENL
     [MP_TAC(SPEC_ALL CSQRT) THEN
      MP_TAC(SPEC `z - Cx(&1)` CSQRT) THEN
      UNDISCH_TAC `~(csqrt z = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
      DISJ1_TAC THEN
      REWRITE_TAC[RE_COMPLEX_DIV_GT_0; complex_mul; RE; RE_CNJ; IM_CNJ] THEN
      ASM_SMT_TAC[REAL_LT_MUL]];
    UNDISCH_TAC `~(csqrt z = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The parity: f(-h) = i^(1 - k) f(h), from the law under S at z and at      *)
(* -1/z and from S S = -i (h |-> -h). A vector of weight 3/2 is odd.         *)
(* ------------------------------------------------------------------------- *)

let DWEIL_AUTOMORPHIC_REFLECT = prove
 (`!N k f h z.
        ~(N = 0) /\ dweil_automorphic N k f /\ z IN upper_halfplane
        ==> f (--h) z = complex_zpow ii (&1 - k) * f h z`,
  REPEAT GEN_TAC THEN REWRITE_TAC[dweil_automorphic; IN_UPPER_HALFPLANE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (LABEL_TAC "per")
     (CONJUNCTS_THEN2 (LABEL_TAC "T") (LABEL_TAC "S")))
   ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `(f:int->complex->complex) h z =
    complex_zpow ii k * --ii * f (--h) z`
  SUBST1_TAC THENL
   [USE_THEN "S" (MP_TAC o SPECL [`h:int`; `--inv z`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[IM_NEG; REAL_NEG_GT0; IM_COMPLEX_INV_LT_0];
      ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_INV_NEG; COMPLEX_NEG_NEG; COMPLEX_INV_INV] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[DWEIL_S_CMUL; ETA_AX] THEN
    ASM_SMT_TAC[DWEIL_S_S; COMPLEX_MUL_ASSOC; COMPLEX_ZPOW_MUL;
      DWEIL_CSQRT_NEG_INV];
    SIMP_TAC[COMPLEX_ZPOW_SUB; II_NZ; COMPLEX_ZPOW_1] THEN
    MP_TAC(SPECL [`ii`; `k:int`] COMPLEX_ZPOW_EQ_0) THEN
    REWRITE_TAC[II_NZ] THEN MP_TAC COMPLEX_POW_II_2 THEN
    CONV_TAC COMPLEX_FIELD]);;

let DWEIL_AUTOMORPHIC_ODD = prove
 (`!N f h z.
        ~(N = 0) /\ dweil_automorphic N (&3) f /\ z IN upper_halfplane
        ==> f (--h) z = --(f h z)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(SUBST1_TAC o SPEC `h:int` o
    MATCH_MP DWEIL_AUTOMORPHIC_REFLECT) THEN
  CONV_TAC(DEPTH_CONV INT_SUB_CONV) THEN
  REWRITE_TAC[COMPLEX_ZPOW_NEG; COMPLEX_ZPOW_2] THEN
  MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_FIELD);;

let DWEIL_AUTOMORPHIC_S_T_S_LEMMA_1 = prove
 (`!a w. cexp(--a) * cexp a * w = w`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CEXP_NEG] THEN
  MP_TAC(SPEC `a:complex` CEXP_NZ) THEN CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* S T S = T^-1 S T^-1 on the values of a vector with the two laws: the      *)
(* point -z / (z - 1) is the image of z under S T S and under T^-1 S T^-1.   *)
(* ------------------------------------------------------------------------- *)

let DWEIL_AUTOMORPHIC_S_T_S = prove
 (`!N k f h z.
        ~(N = 0) /\ dweil_automorphic N k f /\ z IN upper_halfplane
        ==> dweil_s N (dweil_t N (dweil_s N (\j. f j z))) h =
            cexp(--(Cx(&2) * Cx pi * ii *
                    Cx(real_of_int(h pow 2) / &(4 * N)))) *
            dweil_s N
              (\j. cexp(--(Cx(&2) * Cx pi * ii *
                           Cx(real_of_int(j pow 2) / &(4 * N)))) * f j z)
              h`,
  REPEAT GEN_TAC THEN REWRITE_TAC[dweil_automorphic; IN_UPPER_HALFPLANE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (LABEL_TAC "per")
     (CONJUNCTS_THEN2 (LABEL_TAC "T") (LABEL_TAC "S")))
   ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `&0 < Im(--inv z) /\ &0 < Im(--inv z + Cx(&1)) /\
    &0 < Im(z - Cx(&1)) /\ &0 < Im(--inv(z - Cx(&1))) /\
    &0 < Im(--inv(z - Cx(&1)) - Cx(&1))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IM_ADD; IM_SUB; IM_CX; REAL_ADD_RID; REAL_SUB_RZERO;
                    IM_NEG; REAL_NEG_GT0; IM_COMPLEX_INV_LT_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(z = Cx(&0)) /\ ~(z = Cx(&1))` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IM_CX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:int->complex->complex) h (--inv(--inv z + Cx(&1))) =
    complex_zpow (csqrt(z - Cx(&1))) k *
    dweil_s N (dweil_t N (dweil_s N (\j. f j z))) h`
  MP_TAC THENL
   [ASM_SIMP_TAC[DWEIL_T_CMUL; DWEIL_S_CMUL; ETA_AX; COMPLEX_MUL_ASSOC;
      GSYM COMPLEX_ZPOW_MUL; DWEIL_CSQRT_INV_ADD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:int->complex->complex) h (--inv(z - Cx(&1)) - Cx(&1)) =
    cexp(--(Cx(&2) * Cx pi * ii * Cx(real_of_int(h pow 2) / &(4 * N)))) *
    complex_zpow (csqrt(z - Cx(&1))) k *
    dweil_s N
     (\j. cexp(--(Cx(&2) * Cx pi * ii *
                  Cx(real_of_int(j pow 2) / &(4 * N)))) * f j z) h`
  MP_TAC THENL
   [SUBGOAL_THEN
     `!j. (f:int->complex->complex) j z =
          cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int(j pow 2) / &(4 * N))) *
          f j (z - Cx(&1))`
     (fun th -> REWRITE_TAC[th])
    THENL
     [GEN_TAC THEN USE_THEN "T" (MP_TAC o SPECL [`j:int`; `z - Cx(&1)`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[dweil_t; COMPLEX_RING `z - a + a:complex = z`];
      ALL_TAC] THEN
    REWRITE_TAC[DWEIL_AUTOMORPHIC_S_T_S_LEMMA_1] THEN
    USE_THEN "S" (MP_TAC o SPECL [`h:int`; `z - Cx(&1)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "T" (MP_TAC o SPECL [`h:int`; `--inv(z - Cx(&1)) - Cx(&1)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[dweil_t; COMPLEX_RING `z - a + a:complex = z`] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[DWEIL_AUTOMORPHIC_S_T_S_LEMMA_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `--inv(--inv z + Cx(&1)) = --inv(z - Cx(&1)) - Cx(&1)`
  SUBST1_TAC THENL
   [UNDISCH_TAC `~(z = Cx(&0))` THEN UNDISCH_TAC `~(z = Cx(&1))` THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC(COMPLEX_FIELD
   `~(p = Cx(&0)) ==> c * p * r = p * s ==> s = c * r`) THEN
  ASM_REWRITE_TAC[COMPLEX_ZPOW_EQ_0; CSQRT_EQ_0; COMPLEX_SUB_0]);;

(* ------------------------------------------------------------------------- *)
(* A way to a weakly holomorphic form: expansions of the f_h in              *)
(* q = exp(2 pi i z / 4N) with a principal part of one term.                 *)
(* ------------------------------------------------------------------------- *)

let DWEIL_WEAK_FORM_SERIES_LEMMA_1 = prove
 (`!N d z. cexp(Cx(&2) * Cx pi * ii * Cx(&d / &(4 * N)) * z) =
           nome (&(4 * N)) z pow d`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NOME_POW; nome] THEN AP_TERM_TAC THEN
  REWRITE_TAC[CX_DIV; complex_div] THEN CONV_TAC COMPLEX_RING);;

let DWEIL_WEAK_FORM_SERIES = prove
 (`!N k f (c:int->num->complex) (p:int->complex) m.
        ~(N = 0) /\ dweil_automorphic N k f /\
        (!h z. z IN upper_halfplane
               ==> ((\d. c h d *
                         cexp(Cx(&2) * Cx pi * ii * Cx(&d / &(4 * N)) * z))
                    sums
                    (f h z -
                     p h * cexp(--(Cx(&2) * Cx pi * ii *
                                   Cx(&m / &(4 * N)) * z)))) (from 1))
        ==> dweil_weak_form N k f`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[IN_UPPER_HALFPLANE; CEXP_NEG; DWEIL_WEAK_FORM_SERIES_LEMMA_1]
    THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!h z. &0 < Im z
          ==> ((\n. (if n = 0 then (p:int->complex) h
                     else if n <= m then Cx(&0) else c h (n - m)) *
                    nome (&(4 * N)) z pow n) sums
               nome (&(4 * N)) z pow m * (f:int->complex->complex) h z)
              (from 0)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`h:int`; `z:complex`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `nome (&(4 * N)) z pow m` o
      MATCH_MP SERIES_COMPLEX_LMUL) THEN
    ABBREV_TAC `q = nome (&(4 * N)) z` THEN
    SUBGOAL_THEN `~(q pow m = Cx(&0))` ASSUME_TAC THENL
     [EXPAND_TAC "q" THEN REWRITE_TAC[COMPLEX_POW_EQ_0; NOME_NZ];
      ALL_TAC] THEN
    ABBREV_TAC
     `a = \n. (if n = 0 then (p:int->complex) h
               else if n <= m then Cx(&0) else c h (n - m)) * q pow n` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `((\d. (a:num->complex)(d + m)) sums
       q pow m * ((f:int->complex->complex) h z - p h * inv(q pow m)))
      (from 1)`
    MP_TAC THENL
     [MATCH_MP_TAC SUMS_EQ THEN
      EXISTS_TAC
       `\x. q pow m * (\d. (c:int->num->complex) h d * q pow d) x` THEN
      ASM_REWRITE_TAC[IN_FROM] THEN X_GEN_TAC `d:num` THEN DISCH_TAC THEN
      EXPAND_TAC "a" THEN
      SUBGOAL_THEN `~(d = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      ASM_REWRITE_TAC[ADD_EQ_0; ARITH_RULE `d + m <= m <=> d = 0`; ADD_SUB;
                      COMPLEX_POW_ADD] THEN
      CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    REWRITE_TAC[SUMS_REINDEX] THEN
    DISCH_THEN(MP_TAC o SPEC `0` o MATCH_MP
     (ONCE_REWRITE_RULE[IMP_CONJ] SUMS_OFFSET_REV)) THEN
    ANTS_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    SIMP_TAC[VSUM_CLAUSES_LEFT; LE_0; ADD_SUB2] THEN
    SUBGOAL_THEN `vsum (0 + 1..m) (a:num->complex) = Cx(&0)` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
      REWRITE_TAC[IN_NUMSEG] THEN ASM_SMT_TAC[COMPLEX_MUL_LZERO;
        COMPLEX_VEC_0];
      ALL_TAC] THEN
    EXPAND_TAC "a" THEN REWRITE_TAC[complex_pow] THEN
    UNDISCH_TAC `~(q pow m = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[dweil_weak_form] THEN CONJ_TAC THENL
   [X_GEN_TAC `h:int` THEN MATCH_MP_TAC HOLOMORPHIC_TRANSFORM THEN
    EXISTS_TAC
     `\z. inv(nome (&(4 * N)) z pow m) *
          (nome (&(4 * N)) z pow m * (f:int->complex->complex) h z)` THEN
    CONJ_TAC THENL
     [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC(COMPLEX_FIELD
       `~(q = Cx(&0)) ==> inv q * q * w = w`) THEN
      REWRITE_TAC[COMPLEX_POW_EQ_0; NOME_NZ];
      MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN CONJ_TAC THENL
       [ASM_SMT_TAC[HOLOMORPHIC_ON_INV; COMPLEX_POW_EQ_0; NOME_NZ;
         HOLOMORPHIC_ON_POW; HOLOMORPHIC_ON_NOME];
        MP_TAC(ISPECL
         [`&(4 * N):real`;
          `\z. nome (&(4 * N)) z pow m * (f:int->complex->complex) h z`;
          `\n. if n = 0 then (p:int->complex) h
               else if n <= m then Cx(&0) else c h (n - m)`;
          `&0:real`] QSERIES_IMP_HOLOMORPHIC) THEN
        ASM_REWRITE_TAC[REAL_OF_NUM_LT; GSYM upper_halfplane;
                        ARITH_RULE `0 < 4 * N <=> ~(N = 0)`]]];
    MAP_EVERY EXISTS_TAC
     [`m:num`;
      `\(h:int) n. if n = 0 then (p:int->complex) h
                   else if n <= m then Cx(&0) else c h (n - m)`] THEN
    ASM_REWRITE_TAC[IN_UPPER_HALFPLANE]]);;
