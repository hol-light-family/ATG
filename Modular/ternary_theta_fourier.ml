(* ========================================================================= *)
(* The Fourier coefficients, in the real part of the first variable, of the  *)
(* theta kernel of Kudla-Millson type on the lattice of integral binary      *)
(* quadratic forms.                                                          *)
(*                                                                           *)
(* For a bounded weight W on the forms q = (a,b,c), a scale m > 0 and points *)
(* w, z of the upper half-plane the kernel theta_km_gen m W w z of           *)
(* Modular/ternary_theta.ml is the sum over the discriminants D of           *)
(*                                                                           *)
(*   e(-D w / m) km_coeff W D (4 pi Im w / m) z,     e(x) = exp(2 pi i x)    *)
(*                                                                           *)
(* (THETA_KM_GEN_EXPANSION of Modular/ternary_theta_sums.ml). If the weight  *)
(* vanishes on the forms whose discriminant is not divisible by a natural    *)
(* number k > 0, only the discriminants D = -k j with j an integer occur,    *)
(* and the function w |-> theta_km_gen m W ((m / k) w) z has the period 1    *)
(* and the expansion                                                         *)
(*                                                                           *)
(*   sum over the integers j of e(j w) km_coeff W (-k j) (4 pi Im w / k) z.  *)
(*                                                                           *)
(* So its Fourier coefficients on the horocycle Im w = y are                 *)
(* exp(-2 pi n y) km_coeff W (-k n) (4 pi y / k) z.                          *)
(*                                                                           *)
(* Main results:                                                             *)
(*   FOURIER_COEFFICIENT_FAMILY_SUM: the Fourier coefficients of an          *)
(*     absolutely convergent trigonometric series. For a summable family c   *)
(*     of complex numbers indexed by the integers, the n-th coefficient on   *)
(*     the unit interval of the function x |-> sum over d of c(d) e(d x)     *)
(*     is c(n).                                                              *)
(*   THETA_KM_GEN_HOROCYCLE_COEFFICIENT: the coefficients on a horocycle     *)
(*     (horocycle_coefficient of Modular/horocycle_coefficients.ml) of the   *)
(*     kernel in the variable w, as above.                                   *)
(*                                                                           *)
(* On the way:                                                               *)
(*   TTF_FAMILY_SUMS_INTEGRAL: termwise integration over a compact interval. *)
(*     If the functions f i, i in k, are integrable on interval[a,c] and     *)
(*     bounded there by a summable family of real numbers, then the sum of   *)
(*     the family is integrable, and its integral is the sum of the          *)
(*     integrals.                                                            *)
(*   TTF_KM_COEFF_EQ_0: km_coeff W D t z = 0 if W vanishes on the forms of   *)
(*     the discriminant D.                                                   *)
(*   TTF_THETA_KM_GEN_EXPANSION: the expansion in the e(j w) above.          *)
(*                                                                           *)
(* Method. Under a summable majorant the finite partial sums of a family     *)
(* converge uniformly (FAMILY_SUM_COMPARISON_UNIFORM of                      *)
(* Multivariate/family_sums.ml), so the sum is a uniform limit of integrable *)
(* functions and is integrated termwise. The integrals of the terms          *)
(* c(d) e((d - n) x) over the unit interval vanish except for d = n          *)
(* (HAS_INTEGRAL_CEXP_UNIT_PERIOD). For the kernel, the terms of the         *)
(* expansion over the discriminants with D not divisible by k vanish and the *)
(* others are indexed by the injective map j |-> -k j (FAMILY_SUMS_SUPERSET, *)
(* FAMILY_SUMS_REINDEX); on the horocycle e(j w) = exp(-2 pi j y) e(j x),    *)
(* and the expansion at x = 0 shows that the coefficients are summable.      *)
(*                                                                           *)
(* Sources: J. H. Bruinier and J. Funke, Traces of CM values of modular      *)
(* functions (Journal fuer die reine und angewandte Mathematik 594, 2006),   *)
(* section 4, for the Fourier expansion of the theta lift; A. Zygmund,       *)
(* Trigonometric Series, chapter I, for the coefficients of a uniformly      *)
(* convergent trigonometric series.                                          *)
(* ========================================================================= *)

needs "Modular/ternary_theta_sums.ml";;
needs "Modular/horocycle_coefficients.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Termwise integration over a compact interval of a family of functions     *)
(* that is dominated by a summable family of real numbers: the finite        *)
(* partial sums converge uniformly on the interval.                          *)
(* ------------------------------------------------------------------------- *)

let TTF_FAMILY_SUMS_INTEGRAL = prove
 (`!(f:A->real^M->real^N) b k a c.
        (!i. i IN k ==> f i integrable_on interval[a,c]) /\
        family_summable k (\i. lift(b i)) /\
        (!i x. i IN k /\ x IN interval[a,c] ==> norm(f i x) <= b i)
        ==> (\x. family_sum k (\i. f i x)) integrable_on interval[a,c] /\
            ((\i. integral (interval[a,c]) (f i)) family_sums
             integral (interval[a,c]) (\x. family_sum k (\i. f i x))) k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!e. &0 < e
        ==> ?t. FINITE t /\ t SUBSET k /\
                !u x. FINITE u /\ t SUBSET u /\ u SUBSET k /\
                      x IN interval[a,c]
                      ==> norm(vsum u (\i. (f:A->real^M->real^N) i x) -
                               family_sum k (\i. f i x)) < e`
  ASSUME_TAC THENL
   [X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A->bool`; `\(x:real^M) (i:A). (f:A->real^M->real^N) i x`;
      `b:A->real`; `e:real`] FAMILY_SUM_COMPARISON_UNIFORM) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
    ASM_SMT_TAC[dist];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. FINITE u /\ u SUBSET k
        ==> (\x. vsum u (\i. (f:A->real^M->real^N) i x)) integrable_on
            interval[a,c]`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[INTEGRABLE_VSUM];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC INTEGRABLE_UNIFORM_LIMIT THEN X_GEN_TAC `e:real` THEN
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN
    ASM_SMT_TAC[NORM_SUB];
    DISCH_TAC] THEN
  REWRITE_TAC[family_sums] THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  ABBREV_TAC `d = e / (&2 * (content(interval[a:real^M,c]) + &1))` THEN
  SUBGOAL_THEN `&0 < d /\ d * content(interval[a:real^M,c]) < e`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`a:real^M`; `c:real^M`] CONTENT_POS_LE) THEN
    EXPAND_TAC "d" THEN
    REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
      ASM_SIMP_TAC[REAL_ARITH `x / y * m = (x * m) / y`; REAL_LT_LDIV_EQ;
                   REAL_ARITH `&0 <= m ==> &0 < &2 * (m + &1)`] THEN
      ASM_SMT_TAC[REAL_LT_MUL]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `d:real`) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `t:A->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `u:A->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `vsum u (\i. integral (interval[a,c]) ((f:A->real^M->real^N) i)) =
    integral (interval[a,c]) (\x. vsum u (\i. f i x))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[INTEGRAL_VSUM];
    ALL_TAC] THEN
  REWRITE_TAC[dist] THEN MATCH_MP_TAC REAL_LET_TRANS THEN
  EXISTS_TAC `d * content(interval[a:real^M,c])` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HAS_INTEGRAL_BOUND THEN
  EXISTS_TAC
   `\x. vsum u (\i. (f:A->real^M->real^N) i x) -
        family_sum k (\i. f i x)` THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE; HAS_INTEGRAL_SUB; GSYM HAS_INTEGRAL_INTEGRAL]);;

(* ------------------------------------------------------------------------- *)
(* The Fourier coefficients of an absolutely convergent trigonometric        *)
(* series: the terms c(d) e(d x) e(-n x) = c(d) e((d - n) x) are bounded by  *)
(* |c(d)|, and their integrals over the unit interval are c(n) for d = n     *)
(* and 0 otherwise.                                                          *)
(* ------------------------------------------------------------------------- *)

let FOURIER_COEFFICIENT_FAMILY_SUM = prove
 (`!(c:int->complex) n.
        family_summable (:int) c
        ==> integral (interval[vec 0,vec 1])
              (\x. family_sum (:int)
                     (\d. c d * cexp(Cx(&2) * Cx pi * ii *
                                     Cx(real_of_int d) * Cx(drop x))) *
                   cexp(--(Cx(&2) * Cx pi * ii *
                           Cx(real_of_int n) * Cx(drop x)))) =
            c n`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `f = \(d:int) (x:real^1).
          (c d * cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int d) * Cx(drop x))) *
          cexp(--(Cx(&2) * Cx pi * ii * Cx(real_of_int n) * Cx(drop x)))` THEN
  SUBGOAL_THEN
   `!d. ((f:int->real^1->complex) d has_integral
         (if d = n then c n else Cx(&0))) (interval[vec 0,vec 1])`
  ASSUME_TAC THENL
   [X_GEN_TAC `d:int` THEN EXPAND_TAC "f" THEN
    MP_TAC(SPEC `d - n:int` HAS_INTEGRAL_CEXP_UNIT_PERIOD) THEN
    REWRITE_TAC[INT_SUB_0; int_sub_th; CX_SUB] THEN
    DISCH_THEN(MP_TAC o SPEC `(c:int->complex) d` o
      MATCH_MP HAS_INTEGRAL_COMPLEX_LMUL) THEN
    MATCH_MP_TAC(MESON[]
     `f = f' /\ i = i'
      ==> ((f:real^1->complex) has_integral i) s
          ==> (f' has_integral i') s`) THEN
    CONJ_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; GSYM COMPLEX_MUL_ASSOC; GSYM CEXP_ADD] THEN
      X_GEN_TAC `x:real^1` THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
      CONV_TAC COMPLEX_RING;
      COND_CASES_TAC THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_RID; COMPLEX_MUL_RZERO]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d x. norm(c d * cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int d) * Cx x)) =
          norm((c:int->complex) d)`
  ASSUME_TAC THENL
   [REWRITE_TAC[COMPLEX_NORM_MUL; NORM_CEXP; GSYM CX_MUL; RE_MUL_CX;
                RE_MUL_II; IM_CX; REAL_MUL_RZERO; REAL_NEG_0; REAL_EXP_0;
                REAL_MUL_RID];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`f:int->real^1->complex`; `\d:int. norm((c:int->complex) d)`; `(:int)`;
    `vec 0:real^1`; `vec 1:real^1`] TTF_FAMILY_SUMS_INTEGRAL) THEN
  REWRITE_TAC[IN_UNIV] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[integrable_on];
      ASM_REWRITE_TAC[FAMILY_SUMMABLE_NORM];
      EXPAND_TAC "f" THEN
      ASM_REWRITE_TAC[COMPLEX_NORM_MUL; NORM_CEXP_2PI_II_INT; REAL_MUL_RID;
                      REAL_LE_REFL]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `(\d. integral (interval[vec 0,vec 1]) ((f:int->real^1->complex) d)) =
    (\d. if d = n then c n else Cx(&0))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[INTEGRAL_UNIQUE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x:real^1. family_sum (:int) (\d. (f:int->real^1->complex) d x)) =
    (\x. family_sum (:int)
           (\d. c d * cexp(Cx(&2) * Cx pi * ii *
                           Cx(real_of_int d) * Cx(drop x))) *
         cexp(--(Cx(&2) * Cx pi * ii * Cx(real_of_int n) * Cx(drop x))))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:real^1` THEN
    EXPAND_TAC "f" THEN
    MATCH_MP_TAC FAMILY_SUM_COMPLEX_RMUL THEN
    MATCH_MP_TAC FAMILY_SUMMABLE_COMPARISON THEN
    ASM_MESON_TAC[FAMILY_SUMMABLE_NORM; REAL_LE_REFL];
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP FAMILY_SUM_UNIQUE) THEN
  MP_TAC(ISPECL
   [`(:int)`; `{n:int}`;
    `\d:int. if d = n then (c:int->complex) n else Cx(&0)`]
   FAMILY_SUM_FINITE_SUPPORT) THEN
  ASM_SIMP_TAC[FINITE_SING; SUBSET_UNIV; IN_SING; VSUM_SING;
               COMPLEX_VEC_0]);;

(* ------------------------------------------------------------------------- *)
(* A weight that lives on the discriminants divisible by k: the sums over    *)
(* the forms of the other discriminants vanish, and the expansion of the     *)
(* kernel over the discriminants becomes an expansion in the powers of e(w)  *)
(* after the substitution w -> (m / k) w.                                    *)
(* ------------------------------------------------------------------------- *)

let TTF_KM_COEFF_EQ_0 = prove
 (`!W D t z. (!q. form_disc q = D ==> W q = Cx(&0))
             ==> km_coeff W D t z = Cx(&0)`,
  ASM_SMT_TAC[km_coeff; COMPLEX_VEC_0; FAMILY_SUM_EQ_0; COMPLEX_MUL_LZERO]);;

let TTF_THETA_KM_GEN_EXPANSION = prove
 (`!m k W B w z.
        &0 < m /\ ~(k = 0) /\ (!q. norm(W q) <= B) /\
        (!q. ~(W q = Cx(&0)) ==> (&k:int) divides form_disc q) /\
        w IN upper_halfplane /\ z IN upper_halfplane
        ==> ((\j. cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int j) * w) *
                  km_coeff W (--(&k * j)) (&4 * pi * Im w / &k) z)
             family_sums theta_km_gen m W (Cx(m / &k) * w) z) (:int)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &k` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`m:real`; `W:int#int#int->complex`; `B:real`; `Cx(m / &k) * w`;
    `z:complex`] THETA_KM_GEN_EXPANSION) THEN
  ASM_REWRITE_TAC[IN_UPPER_HALFPLANE; IM_MUL_CX] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_MUL; REAL_LT_DIV; GSYM IN_UPPER_HALFPLANE];
    ALL_TAC] THEN
  SUBGOAL_THEN `&4 * pi * (m / &k * Im w) / m = &4 * pi * Im w / &k`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < m` THEN UNDISCH_TAC `&0 < &k` THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`(:int)`; `IMAGE (\j:int. --(&k * j)) (:int)`;
    `\D. cexp(--(Cx(&2) * Cx pi * ii * Cx(real_of_int D / m) *
                 Cx(m / &k) * w)) *
         km_coeff W D (&4 * pi * Im w / &k) z`;
    `theta_km_gen m W (Cx(m / &k) * w) z`] FAMILY_SUMS_SUPERSET) THEN
  REWRITE_TAC[SUBSET_UNIV; IN_UNIV] THEN ANTS_TAC THENL
   [X_GEN_TAC `D:int` THEN REWRITE_TAC[IN_IMAGE; IN_UNIV] THEN DISCH_TAC THEN
    REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_ENTIRE] THEN DISJ2_TAC THEN
    MATCH_MP_TAC TTF_KM_COEFF_EQ_0 THEN X_GEN_TAC `q:int#int#int` THEN
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `q:int#int#int` o
      check (is_imp o snd o dest_forall o concl)) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `~q ==> (~p ==> q) ==> p`) THEN
    REWRITE_TAC[int_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:int` SUBST_ALL_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN REWRITE_TAC[] THEN
    EXISTS_TAC `--j:int` THEN INT_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[FAMILY_SUMS_REINDEX; INT_EQ_NEG2; INT_EQ_MUL_LCANCEL;
               INT_OF_NUM_EQ] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; o_THM] THEN X_GEN_TAC `j:int` THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[int_neg_th; int_mul_th; int_of_num_th; CX_NEG; CX_DIV;
              CX_MUL] THEN
  SUBGOAL_THEN `~(Cx m = Cx(&0)) /\ ~(Cx(&k) = Cx(&0))` MP_TAC THENL
   [REWRITE_TAC[CX_INJ] THEN ASM_REAL_ARITH_TAC;
    CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The Fourier coefficients on a horocycle. For w = x + i y the term of j is *)
(* exp(-2 pi j y) km_coeff W (-k j) (4 pi y / k) z times e(j x).             *)
(* ------------------------------------------------------------------------- *)

let THETA_KM_GEN_HOROCYCLE_COEFFICIENT = prove
 (`!m k W B n y z.
        &0 < m /\ ~(k = 0) /\ (!q. norm(W q) <= B) /\
        (!q. ~(W q = Cx(&0)) ==> (&k:int) divides form_disc q) /\
        &0 < y /\ z IN upper_halfplane
        ==> horocycle_coefficient
              (\w. theta_km_gen m W (Cx(m / &k) * w) z) n y =
            Cx(exp(--(&2 * pi * real_of_int n * y))) *
            km_coeff W (--(&k * n)) (&4 * pi * y / &k) z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[horocycle_coefficient] THEN
  ABBREV_TAC
   `c = \j:int. Cx(exp(--(&2 * pi * real_of_int j * y))) *
                km_coeff W (--(&k * j)) (&4 * pi * y / &k) z` THEN
  SUBGOAL_THEN
   `!x:real^1.
        ((\j. c j * cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int j) *
                         Cx(drop x)))
         family_sums
         theta_km_gen m W (Cx(m / &k) * (Cx(drop x) + ii * Cx y)) z) (:int)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:real^1` THEN
    MP_TAC(SPECL
     [`m:real`; `k:num`; `W:int#int#int->complex`; `B:real`;
      `Cx(drop x) + ii * Cx y`; `z:complex`] TTF_THETA_KM_GEN_EXPANSION) THEN
    ASM_REWRITE_TAC[IN_UPPER_HALFPLANE; IM_ADD; IM_CX; IM_MUL_II; RE_CX;
                    REAL_ADD_LID] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    EXPAND_TAC "c" THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `j:int` THEN
    REWRITE_TAC[CX_EXP; CX_NEG; CX_MUL] THEN
    MATCH_MP_TAC(COMPLEX_RING
     `e = a * b ==> e * K = (a * K) * b:complex`) THEN
    REWRITE_TAC[GSYM CEXP_ADD] THEN AP_TERM_TAC THEN
    MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `family_summable (:int) (c:int->complex)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o MATCH_MP FAMILY_SUMS_SUMMABLE o
      SPEC `vec 0:real^1`) THEN
    REWRITE_TAC[DROP_VEC; COMPLEX_MUL_RZERO; CEXP_0; COMPLEX_MUL_RID;
                ETA_AX];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `(c:int->complex) n` THEN CONJ_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o SPEC `n:int` o
      MATCH_MP FOURIER_COEFFICIENT_FAMILY_SUM) THEN
    ASM_SIMP_TAC[FAMILY_SUM_UNIQUE];
    EXPAND_TAC "c" THEN REWRITE_TAC[]]);;
