(* ========================================================================= *)
(* The coefficient sums of the theta kernel of Kudla and Millson on the      *)
(* binary quadratic forms for a large Gaussian parameter.                    *)
(*                                                                           *)
(* Notation of Modular/ternary_theta.ml: a form is q = (a,b,c), z = x + i y  *)
(* is a point of the upper half-plane, Q = form_qz q z, D = form_disc q,     *)
(*                                                                           *)
(*   km_schwartz t q z = ((t / pi) (Q - D) - 1 / (2 pi)) exp(-t Q),          *)
(*                                                                           *)
(* and km_coeff W D t z is the sum of W q * km_schwartz t q z over the forms *)
(* q of discriminant D, for a weight W:int#int#int->complex. Here the        *)
(* weights have |W q| <= 1, and the sums are bounded by constant multiples   *)
(* of exp(-t D), uniformly in the weight and in large t. A sum is the sum of *)
(* its parts with a <> 0 and with a = 0 (KM_COEFF_SPLIT of Modular/          *)
(* ternary_theta_slices.ml), which are sums of the same kind for the weights *)
(* that vanish for a = 0 and for a <> 0; the two parts behave differently.   *)
(*                                                                           *)
(*   KM_COEFF_LARGE_A: for a weight that vanishes on the forms with a = 0    *)
(*     and for every D there is K such that, for t >= 1 and y >= 1 / 2,      *)
(*         |km_coeff W D t z| <= K y^2 exp(-y^2 / 4) exp(-t D),              *)
(*     and, where D <= y^2,                                                  *)
(*         |km_coeff W D t z| <= K y^2 exp(-t y^2 / 8) exp(-t D).            *)
(*   KM_COEFF_DEGENERATE_BOUND: for a weight that vanishes on the forms with *)
(*     a <> 0 and has the period N > 0 in c, and for all D, t > 0, y > 0,    *)
(*         |km_coeff W D t z| <= K N exp(-t D)                               *)
(*     with an absolute constant K (K = 6 will do).                          *)
(*   KM_COEFF_DEGENERATE_ZERO: for a weight that vanishes on the forms with  *)
(*     a <> 0 and at the form 0, and for 0 < y, y^2 <= t,                    *)
(*         |km_coeff W 0 t z| <= K exp(-t / (2 y^2))                         *)
(*     with an absolute constant K.                                          *)
(*                                                                           *)
(* Method. In the coordinates A = a y, B = 2 a x + b,                        *)
(* C = (a x^2 + b x + c) / y of a form at z one has Q - D = (A + C)^2 >= 0,  *)
(* D = B^2 - 4 A C, and E = 2 Q - D = 2 A^2 + B^2 + 2 C^2. Since             *)
(* s exp(-s) <= 1,                                                           *)
(*                                                                           *)
(*   TTL_KM_SCHWARTZ_BOUND:                                                  *)
(*     |km_schwartz t q z| <= (5 / (2 pi)) exp(-t D) exp(-(t / 2) (Q - D)).  *)
(*                                                                           *)
(* The forms with a <> 0. Q - D = (E - D) / 2, so for t >= 1                 *)
(* exp(-(t / 2) (Q - D)) <= exp(D / 4) exp(-E / 4). If D <= y^2 then         *)
(* D <= A^2, because a is a non-zero integer, and                            *)
(* Q - D = A^2 + C^2 + (B^2 - D) / 2 >= E / 4 (TTL_FORM_QZ_LARGE_A), so      *)
(* exp(-(t / 2) (Q - D)) <= exp(-(t / 8) E). The finite sums of exp(-c0 E)   *)
(* over forms with a <> 0 are at most K y^2 exp(-c0 y^2) for y >= 1 / 2,     *)
(* with K independent of c0 >= c1 > 0 (GAUSS_SUM_A of Modular/               *)
(* ternary_theta_slices.ml). TTL_KM_COEFF_A_BOUND is the common statement:   *)
(* if exp(-(t / 2) (Q - D)) <= M exp(-c0 E) for the forms of discriminant D  *)
(* with a <> 0 then |km_coeff W D t z| <= K M y^2 exp(-c0 y^2) exp(-t D).    *)
(*                                                                           *)
(* The forms with a = 0 and a weight of period N in c. They lie on the at    *)
(* most two lines (0,b,c) with b^2 = D, and Poisson summation along each     *)
(* line (KM_COEFF_DEGENERATE of Modular/ternary_theta_slices.ml) turns the   *)
(* sum into exp(-t D) times the sum over these b of                          *)
(*                                                                           *)
(*   (y / N) sum_n What_b(n) g(n y / N) e(n b x / N),                        *)
(*   g(xi) = -(pi sqrt pi / (t sqrt t)) xi^2 exp(-pi^2 xi^2 / t),            *)
(*                                                                           *)
(* where What_b, the finite Fourier transform of c |-> W(0,b,c), has         *)
(* absolute value at most N. The sum over n of (y / N) |g(n y / N)| is a     *)
(* Riemann sum, with the mesh h = y / N, of a function whose integral over   *)
(* the line, 1 / (2 pi), does not depend on t; and these Riemann sums are    *)
(* bounded for all meshes at once:                                           *)
(*                                                                           *)
(*   TTL_CAUCHY_SUM_INT: for s > 0 the sum of s / (1 + (n s)^2) over a       *)
(*     finite set of integers n <> 0 is at most pi (by the mean value        *)
(*     theorem s / (1 + (x + s)^2) <= atn(x + s) - atn x for x >= 0, and     *)
(*     the sum over n = 1, ..., r telescopes to atn(r s) < pi / 2);          *)
(*   TTL_GAUSSIAN_MOMENT_SUM: for s > 0 the sum of                           *)
(*     s (n s)^2 exp(-(n s)^2) over a finite set of integers n is at most    *)
(*     3 pi (u exp(-u) <= 3 / (1 + u) for u >= 0);                           *)
(*   TTL_KM_DUAL_SUM: for t > 0 and h > 0 the sum of h |g(n h)| over a       *)
(*     finite set of integers n is at most 3 (s = pi h / sqrt t).            *)
(*                                                                           *)
(* The estimate of a Gaussian sum by 2 + 2 / c (GAUSSIAN_SUM_INT_BOUND of    *)
(* Multivariate/gaussian_sums.ml) would lose a factor 1 / s here.            *)
(*                                                                           *)
(* The forms with a = 0 and D = 0 are the (0,0,c), where Q = c^2 / y^2. For  *)
(* c <> 0 and y^2 <= t the term of c is at most                              *)
(* (5 / (2 pi)) exp(-(t / (2 y^2)) c^2), and                                 *)
(* (t / y^2) c^2 >= t / y^2 + c^2 - 1; the sum over c of exp(-c^2 / 2) is    *)
(* bounded (GAUSSIAN_SUM_INT_TRIPLES_BOUND of Multivariate/                  *)
(* gaussian_sums.ml). No periodicity is needed.                              *)
(*                                                                           *)
(* The bounds are those by which the Fourier coefficients of non-positive    *)
(* index of a theta lift are found as limits for Im w -> oo: J. H. Bruinier  *)
(* and J. Funke, Traces of CM values of modular functions (Journal fuer die  *)
(* reine und angewandte Mathematik 594, 2006), section 4 (the kernel at the  *)
(* cusps by partial Poisson summation; the Fourier expansion of the lift);   *)
(* S. Kudla and J. Millson, The theta correspondence and harmonic forms I    *)
(* (Mathematische Annalen 274, 1986), for the function.                      *)
(* ========================================================================= *)

needs "Modular/ternary_theta_slices.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Riemann sums of 1 / (1 + u^2) with an arbitrary mesh s > 0. The function  *)
(* decreases on u >= 0, so s / (1 + (x + s)^2) is at most the increase of    *)
(* the arctangent from x to x + s; the sums over the positive multiples of   *)
(* s telescope and stay below pi / 2, and the sums over all non-zero         *)
(* multiples below pi.                                                       *)
(* ------------------------------------------------------------------------- *)

let TTL_ATN_STEP = prove
 (`!s x. &0 < s /\ &0 <= x
         ==> s / (&1 + (x + s) pow 2) <= atn(x + s) - atn x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`atn`; `\x:real. inv(&1 + x pow 2)`; `x:real`; `x + s:real`]
    REAL_MVT_VERY_SIMPLE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[HAS_REAL_DERIVATIVE_ATREAL_WITHIN; HAS_REAL_DERIVATIVE_ATN];
    ALL_TAC] THEN
  REWRITE_TAC[IN_REAL_INTERVAL] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:real` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[REAL_ARITH `(x + s) - x:real = s`] THEN
  ASM_SMT_TAC[real_div; REAL_LE_LMUL; REAL_LE_INV2;
    REAL_LE_POW_2; REAL_LE_LADD; REAL_POW_LE2]);;

let TTL_CAUCHY_SUM_NUM = prove
 (`!s n. &0 < s
         ==> sum (1..n) (\m. s / (&1 + (&m * s) pow 2)) <= atn(&n * s)`,
  GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  INDUCT_TAC THEN
  REWRITE_TAC[SUM_CLAUSES_NUMSEG; ARITH_RULE `1 <= SUC n`] THENL
   [REWRITE_TAC[ARITH; REAL_MUL_LZERO; ATN_0; REAL_LE_REFL]; ALL_TAC] THEN
  MP_TAC(SPECL [`s:real`; `&n * s`] TTL_ATN_STEP) THEN
  ASM_SMT_TAC[REAL_LE_MUL]);;

let TTL_CAUCHY_SUM_POS = prove
 (`!s (v:int->bool).
        &0 < s /\ FINITE v /\ (!n. n IN v ==> &0 < n)
        ==> sum v (\n. s / (&1 + (real_of_int n * s) pow 2)) <= pi / &2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?r. IMAGE num_of_int (v:int->bool) SUBSET 0..r`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM FINITE_SUBSET_NUMSEG; FINITE_IMAGE];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `sum (1..r) (\m. s / (&1 + (&m * s) pow 2))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE_INCLUDED THEN EXISTS_TAC `int_of_num` THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_DIV; REAL_LE_ADD; REAL_LE_POW_2; REAL_LT_IMP_LE;
                   REAL_LT_01];
      X_GEN_TAC `n:int` THEN DISCH_TAC THEN
      EXISTS_TAC `num_of_int n` THEN
      ASM_SIMP_TAC[IN_NUMSEG; INT_OF_NUM_OF_INT; INT_LT_IMP_LE] THEN
      REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[];
        FIRST_X_ASSUM(MP_TAC o SPEC `num_of_int n` o
          REWRITE_RULE[SUBSET; IN_NUMSEG]) THEN
        ANTS_TAC THENL [ASM SET_TAC[]; SIMP_TAC[]];
        ASM_SMT_TAC[REAL_LE_REFL]]];
    TRANS_TAC REAL_LE_TRANS `atn(&r * s)` THEN
    ASM_SIMP_TAC[TTL_CAUCHY_SUM_NUM; ATN_BOUNDS; REAL_LT_IMP_LE]]);;

let TTL_CAUCHY_SUM_INT = prove
 (`!s (v:int->bool).
        &0 < s /\ FINITE v /\ ~(&0 IN v)
        ==> sum v (\n. s / (&1 + (real_of_int n * s) pow 2)) <= pi`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(REAL_ARITH
   `!a b. a + b = x /\ a <= p / &2 /\ b <= p / &2 ==> x <= p`) THEN
  MAP_EVERY EXISTS_TAC
   [`sum {n:int | n IN v /\ &0 < n}
         (\n. s / (&1 + (real_of_int n * s) pow 2))`;
    `sum {n:int | n IN v /\ ~(&0 < n)}
         (\n. s / (&1 + (real_of_int n * s) pow 2))`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SUM_UNION_EQ THEN ASM_REWRITE_TAC[] THEN SET_TAC[];
    ASM_SIMP_TAC[TTL_CAUCHY_SUM_POS; FINITE_RESTRICT; IN_ELIM_THM];
    TRANS_TAC REAL_LE_TRANS
     `sum (IMAGE (\n:int. --n) {n:int | n IN v /\ ~(&0 < n)})
          (\n. s / (&1 + (real_of_int n * s) pow 2))` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[REAL_EQ_IMP_LE; SUM_IMAGE; SUM_EQ; o_THM; int_neg_th];
      MATCH_MP_TAC TTL_CAUCHY_SUM_POS THEN
      ASM_SIMP_TAC[FINITE_RESTRICT; FINITE_IMAGE] THEN
      ASM_SMT_TAC[FORALL_IN_IMAGE]]]);;

(* ------------------------------------------------------------------------- *)
(* Riemann sums of u^2 exp(-u^2). For u >= 0 the first two terms of the      *)
(* exponential series give u exp(-u) <= 1 and u^2 exp(-u) <= 2, so           *)
(* u exp(-u) <= 3 / (1 + u), and the sums are at most 3 times those of the   *)
(* last section. The term of n = 0 vanishes.                                 *)
(* ------------------------------------------------------------------------- *)

let TTL_EXP_CAUCHY = prove
 (`!x. &0 <= x ==> x * exp(--x) <= &3 / (&1 + x)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_ARITH `&0 <= x ==> &0 < &1 + x`] THEN
  ASM_SMT_TAC[REAL_POW_EXP_BOUND; REAL_POW_2]);;

let TTL_GAUSSIAN_MOMENT_SUM = prove
 (`!s (v:int->bool).
        &0 < s /\ FINITE v
        ==> sum v (\n. s * (real_of_int n * s) pow 2 *
                       exp(--((real_of_int n * s) pow 2))) <= &3 * pi`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS
   `sum (v DELETE (&0:int))
        (\n. &3 * s / (&1 + (real_of_int n * s) pow 2))` THEN
  CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS
     `sum (v DELETE (&0:int))
          (\n. s * (real_of_int n * s) pow 2 *
               exp(--((real_of_int n * s) pow 2)))` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[SUM_SUPERSET];
      ASM_SMT_TAC[SUM_LE; FINITE_DELETE; REAL_LE_LMUL;
        REAL_LT_IMP_LE; TTL_EXP_CAUCHY; REAL_LE_POW_2]];
    REWRITE_TAC[SUM_LMUL] THEN ASM_SMT_TAC[TTL_CAUCHY_SUM_INT;
      FINITE_DELETE]]);;

(* ------------------------------------------------------------------------- *)
(* The Fourier transform of the function of Kudla and Millson in one         *)
(* variable is -(pi sqrt pi / (t sqrt t)) xi^2 exp(-pi^2 xi^2 / t). Its      *)
(* Riemann sums with the mesh h are those of the last section with           *)
(* s = pi h / sqrt t, times sqrt pi / pi^2 <= 1 / pi: they are at most 3,    *)
(* for all t > 0 and h > 0.                                                  *)
(* ------------------------------------------------------------------------- *)

let TTL_SQRT_PI_LE = prove
 (`sqrt pi <= pi`,
  MATCH_MP_TAC REAL_LE_LSQRT THEN REWRITE_TAC[REAL_POW_2] THEN
  CONJ_TAC THENL [MP_TAC PI_POS THEN REAL_ARITH_TAC; ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN MP_TAC PI_APPROX_32 THEN REAL_ARITH_TAC);;

let TTL_KM_DUAL_SUM = prove
 (`!t h (v:int->bool).
        &0 < t /\ &0 < h /\ FINITE v
        ==> h * sum v (\n. (pi * sqrt pi / (t * sqrt t)) *
                           (real_of_int n * h) pow 2 *
                           exp(--(pi pow 2 * (real_of_int n * h) pow 2 / t)))
            <= &3`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`pi * h / sqrt t`; `v:int->bool`]
    TTL_GAUSSIAN_MOMENT_SUM) THEN
  ASM_SIMP_TAC[REAL_LT_MUL; REAL_LT_DIV; PI_POS; SQRT_POS_LT] THEN
  MP_TAC TTL_SQRT_PI_LE THEN MP_TAC PI_POS THEN
  MP_TAC(SPEC `t:real` SQRT_POS_LT) THEN MP_TAC(SPEC `t:real` SQRT_POW_2) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
  ABBREV_TAC `p = sqrt pi` THEN ABBREV_TAC `r = sqrt t` THEN
  DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  DISCH_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!n. (pi * p / (r pow 2 * r)) * (real_of_int n * h) pow 2 *
        exp(--(pi pow 2 * (real_of_int n * h) pow 2 / r pow 2)) =
        p / (pi pow 2 * h) *
        pi * h / r * (real_of_int n * pi * h / r) pow 2 *
        exp(--((real_of_int n * pi * h / r) pow 2))`
   (fun th -> REWRITE_TAC[th])
  THENL
   [GEN_TAC THEN
    SUBGOAL_THEN
     `pi pow 2 * (real_of_int n * h) pow 2 / r pow 2 =
      (real_of_int n * pi * h / r) pow 2`
    SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < r` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[SUM_LMUL] THEN
  ABBREV_TAC
   `sv = sum v (\n. (real_of_int n * pi * h / r) pow 2 *
                    exp(--((real_of_int n * pi * h / r) pow 2)))` THEN
  DISCH_TAC THEN
  TRANS_TAC REAL_LE_TRANS `p / pi pow 2 * &3 * pi` THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `h * p / (pi pow 2 * h) * pi * h / r * sv =
      p / pi pow 2 * (pi * h / r) * sv`
    SUBST1_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`&0 < r`; `&0 < pi`; `&0 < h`] THEN
      CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    ASM_SMT_TAC[REAL_LE_LMUL; REAL_LE_DIV; REAL_POW_LE; SQRT_POS_LE];
    SUBGOAL_THEN `p / pi pow 2 * &3 * pi = &3 * p / pi`
    SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < pi` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_ARITH `&3 * x <= &3 <=> x <= &1`; REAL_LE_LDIV_EQ;
      REAL_MUL_LID]]);;

(* ------------------------------------------------------------------------- *)
(* The function of Kudla and Millson of one form. With P = Q - D >= 0 it is  *)
(* ((t / pi) P - 1 / (2 pi)) exp(-t D) exp(-t P), and                        *)
(* ((t / pi) P + 1 / (2 pi)) exp(-(t / 2) P) <= 2 / pi + 1 / (2 pi).         *)
(* ------------------------------------------------------------------------- *)

let TTL_FORM_QZ_SUB_DISC_POS = prove
 (`!q z. &0 < Im z ==> &0 <= form_qz q z - real_of_int(form_disc q)`,
  ASM_SIMP_TAC[FORALL_PAIR_THM; FORM_QZ_SUB_DISC; REAL_LE_POW_2]);;

let TTL_KAPPA_POS = prove
 (`&0 <= &5 / (&2 * pi)`,
  MATCH_MP_TAC REAL_LE_DIV THEN MP_TAC PI_POS THEN REAL_ARITH_TAC);;

let TTL_KM_SCHWARTZ_BOUND = prove
 (`!t q z.
        &0 <= t /\ &0 < Im z
        ==> abs(km_schwartz t q z) <=
            &5 / (&2 * pi) * exp(--(t * real_of_int(form_disc q))) *
            exp(--(t / &2 * (form_qz q z - real_of_int(form_disc q))))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[km_schwartz] THEN
  MP_TAC(SPEC_ALL TTL_FORM_QZ_SUB_DISC_POS) THEN
  ABBREV_TAC `p = form_qz q z - real_of_int(form_disc q)` THEN DISCH_TAC THEN
  SUBGOAL_THEN `form_qz q z = p + real_of_int(form_disc q)` SUBST1_TAC THENL
   [EXPAND_TAC "p" THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `x = t / &2 * p` THEN
  SUBGOAL_THEN `&0 <= x` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `exp(--(t * (p + real_of_int(form_disc q)))) =
    exp(--(t * real_of_int(form_disc q))) * exp(--x) * exp(--x)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[REAL_EXP_ADD];
    ALL_TAC] THEN
  SUBGOAL_THEN `t / pi * p - inv(&2 * pi) = (&4 * x - &1) / (&2 * pi)`
  SUBST1_TAC THENL
   [EXPAND_TAC "x" THEN MP_TAC PI_POS THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  SIMP_TAC[REAL_ABS_MUL; REAL_ABS_DIV; REAL_ABS_EXP; REAL_ABS_NUM; PI_POS;
    REAL_ARITH `&0 < x ==> abs x = x`; REAL_ARITH `a / c * d * e * e' <= &5 / c
    * d * e <=> (d * e) * (a * e') / c <= (d * e) * &5 / c`] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN
  SIMP_TAC[REAL_LE_MUL; REAL_EXP_POS_LE; REAL_LE_DIV2_EQ; REAL_LT_MUL; PI_POS;
    REAL_ARITH `&0 < &2`] THEN
  TRANS_TAC REAL_LE_TRANS `(&4 * x + &1) * exp(--x)` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LE_RMUL; REAL_EXP_POS_LE];
    ALL_TAC] THEN
  MP_TAC(SPECL [`1`; `x:real`] REAL_POW_EXP_BOUND) THEN
  ASM_REWRITE_TAC[REAL_POW_1] THEN CONV_TAC NUM_REDUCE_CONV THEN
  SUBGOAL_THEN `exp(--x) <= &1` MP_TAC THENL
   [ASM_SMT_TAC[REAL_EXP_0; REAL_EXP_MONO_LE];
    ALL_TAC] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The forms with a <> 0: the common statement. The weight vanishes on the   *)
(* forms with a = 0, so a finite partial sum is a sum over forms with        *)
(* a <> 0, where the terms are at most (5 / (2 pi)) exp(-t D) M exp(-c0 E),  *)
(* E = 2 Q - D; the finite sums of exp(-c0 E) over such forms are at most    *)
(* K y^2 exp(-c0 y^2) for c0 >= c1 and y >= 1 / 2. No summability is used:   *)
(* the norm of the sum of a family is at most any bound of the finite sums   *)
(* of its norms.                                                             *)
(* ------------------------------------------------------------------------- *)

let TTL_KM_COEFF_A_BOUND = prove
 (`!c1. &0 < c1
        ==> ?K. &0 <= K /\
                !W D t z c0 M.
                    (!q. norm(W q) <= &1) /\
                    (!b c. W(&0,b,c) = Cx(&0)) /\
                    &0 <= t /\ &1 / &2 <= Im z /\ c1 <= c0 /\ &0 <= M /\
                    (!q. form_disc q = D /\ ~(FST q = &0)
                         ==> exp(--(t / &2 *
                                    (form_qz q z - real_of_int D))) <=
                             M * exp(--(c0 * (&2 * form_qz q z -
                                              real_of_int D))))
                    ==> norm(km_coeff W D t z) <=
                        K * M * Im z pow 2 * exp(--(c0 * Im z pow 2)) *
                        exp(--(t * real_of_int D))`,
  X_GEN_TAC `c1:real` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`c1:real`; `0`] GAUSS_SUM_A) THEN
  ASM_REWRITE_TAC[real_pow; REAL_MUL_LID] THEN
  DISCH_THEN(X_CHOOSE_THEN `K0:real` (LABEL_TAC "K0")) THEN
  EXISTS_TAC `&5 / (&2 * pi) * abs K0` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS; TTL_KAPPA_POS];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[km_coeff] THEN
  SUBGOAL_THEN `&0 < Im z` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC FAMILY_SUM_NORM_LE THEN
  X_GEN_TAC `u:int#int#int->bool` THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS
   `sum {q:int#int#int | q IN u /\ ~(FST q = &0)}
        (\q. (&5 / (&2 * pi) * M * exp(--(t * real_of_int D))) *
             exp(--(c0 * (&2 * form_qz q z - real_of_int(form_disc q)))))` THEN
  CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS
     `sum {q:int#int#int | q IN u /\ ~(FST q = &0)}
          (\q. norm(W q * Cx(km_schwartz t q z)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_EQ_IMP_LE THEN MATCH_MP_TAC SUM_SUPERSET THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM; FORALL_PAIR_THM] THEN
      ASM_SMT_TAC[COMPLEX_MUL_LZERO; COMPLEX_NORM_0];
      ALL_TAC] THEN
    MATCH_MP_TAC SUM_LE THEN ASM_SIMP_TAC[FINITE_RESTRICT; IN_ELIM_THM] THEN
    X_GEN_TAC `q:int#int#int` THEN STRIP_TAC THEN
    SUBGOAL_THEN `form_disc(q:int#int#int) = D` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
    TRANS_TAC REAL_LE_TRANS `&1 * abs(km_schwartz t q z)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS];
      ALL_TAC] THEN
    REWRITE_TAC[REAL_MUL_LID] THEN
    MP_TAC(SPEC_ALL TTL_KM_SCHWARTZ_BOUND) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] REAL_LE_TRANS) THEN
    ASM_SIMP_TAC[REAL_ARITH `(k * m * e) * g:real = k * e * m * g`;
      REAL_LE_LMUL; REAL_LE_MUL; REAL_LE_DIV; REAL_EXP_POS_LE; REAL_POS;
      PI_POS_LE];
    ALL_TAC] THEN
  REWRITE_TAC[SUM_LMUL] THEN
  REMOVE_THEN "K0" (MP_TAC o SPECL
   [`c0:real`; `z:complex`;
    `{q:int#int#int | q IN u /\ ~(FST q = &0)}`]) THEN
  ASM_SIMP_TAC[FINITE_RESTRICT; IN_ELIM_THM] THEN DISCH_TAC THEN
  TRANS_TAC REAL_LE_TRANS
   `(&5 / (&2 * pi) * M * exp(--(t * real_of_int D))) *
    abs K0 * Im z pow 2 * exp(--(c0 * Im z pow 2))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_MUL; TTL_KAPPA_POS; REAL_EXP_POS_LE];
      FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH
       `s <= k * x ==> k * x <= a * x ==> s <= a * x`)) THEN
      ASM_SIMP_TAC[REAL_LE_RMUL; REAL_LE_MUL; REAL_LE_POW_2; REAL_EXP_POS_LE;
                   REAL_ABS_LE]];
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The forms with a <> 0 where D <= y^2: then D <= y^2 <= A^2, and with      *)
(* D = B^2 - 4 A C this gives Q - D = (A + C)^2 >= (2 A^2 + B^2 + 2 C^2) / 4 *)
(* (the difference is at least (B^2 + 2 C^2) / 4).                           *)
(* ------------------------------------------------------------------------- *)

let TTL_FORM_QZ_LARGE_A = prove
 (`!q z. &0 < Im z /\ ~(FST q = &0) /\
         real_of_int(form_disc q) <= Im z pow 2
         ==> (&2 * form_qz q z - real_of_int(form_disc q)) / &4 <=
             form_qz q z - real_of_int(form_disc q)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `z:complex`] THEN
  STRIP_TAC THEN
  MP_TAC(SPEC_ALL FORM_QZ_MAJORANT) THEN
  MP_TAC(SPEC `a:int` TSL_INT_NZ_SQUARE) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[FST]; ALL_TAC] THEN
  ABBREV_TAC `B = &2 * real_of_int a * Re z + real_of_int b` THEN
  ABBREV_TAC
   `C = (real_of_int a * Re z pow 2 + real_of_int b * Re z +
         real_of_int c) / Im z` THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `Im z pow 2 <= (real_of_int a * Im z) pow 2` MP_TAC THENL
   [REWRITE_TAC[REAL_POW_MUL] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_LE_POW_2];
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LE_POW_2]);;

(* ------------------------------------------------------------------------- *)
(* The forms with a <> 0: the two bounds. For t >= 1,                        *)
(* exp(-(t / 2) (Q - D)) <= exp(-(Q - D) / 2) = exp(D / 4) exp(-E / 4); and  *)
(* where D <= y^2, exp(-(t / 2) (Q - D)) <= exp(-(t / 8) E).                 *)
(* ------------------------------------------------------------------------- *)

let KM_COEFF_LARGE_A = prove
 (`!D. ?K. !W t z.
        (!q. norm(W q) <= &1) /\ (!b c. W(&0,b,c) = Cx(&0)) /\
        &1 <= t /\ &1 / &2 <= Im z
        ==> norm(km_coeff W D t z) <=
            K * Im z pow 2 * exp(--(Im z pow 2 / &4)) *
            exp(--(t * real_of_int D)) /\
            (real_of_int D <= Im z pow 2
             ==> norm(km_coeff W D t z) <=
                 K * Im z pow 2 * exp(--(t * Im z pow 2 / &8)) *
                 exp(--(t * real_of_int D)))`,
  X_GEN_TAC `D:int` THEN
  MP_TAC(SPEC `&1 / &8` TTL_KM_COEFF_A_BOUND) THEN
  MP_TAC(SPEC `&1 / &4` TTL_KM_COEFF_A_BOUND) THEN
  REWRITE_TAC[REAL_ARITH `&0 < &1 / &4 /\ &0 < &1 / &8`] THEN
  DISCH_THEN(X_CHOOSE_THEN `K1:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "K1"))) THEN
  DISCH_THEN(X_CHOOSE_THEN `K2:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "K2"))) THEN
  EXISTS_TAC `K1 * exp(real_of_int D / &4) + K2` THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Im z /\ &0 <= t` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [REMOVE_THEN "K1" (MP_TAC o SPECL
     [`W:int#int#int->complex`; `D:int`; `t:real`; `z:complex`;
      `&1 / &4`; `exp(real_of_int D / &4)`]) THEN
    ASM_REWRITE_TAC[REAL_LE_REFL; REAL_EXP_POS_LE] THEN ANTS_TAC THENL
     [X_GEN_TAC `q:int#int#int` THEN STRIP_TAC THEN
      REWRITE_TAC[GSYM REAL_EXP_ADD; REAL_EXP_MONO_LE] THEN
      MP_TAC(SPEC_ALL TTL_FORM_QZ_SUB_DISC_POS) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MATCH_MP_TAC(REAL_ARITH
       `&0 <= (t - &1) * (Q - d)
        ==> --(t / &2 * (Q - d)) <=
            d / &4 + --(&1 / &4 * (&2 * Q - d))`) THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] REAL_LE_TRANS) THEN
    ASM_SIMP_TAC[REAL_ARITH `&1 / &4 * x = x / &4`;
      REAL_ARITH `k1 * e * y * g * h <= (k1 * e + k2) * y * g * h <=> &0 <= k2
      * y * g * h`; REAL_LE_MUL; REAL_LE_POW_2; REAL_EXP_POS_LE];
    DISCH_TAC THEN
    REMOVE_THEN "K2" (MP_TAC o SPECL
     [`W:int#int#int->complex`; `D:int`; `t:real`; `z:complex`;
      `t / &8`; `&1`]) THEN
    ASM_REWRITE_TAC[REAL_POS; REAL_MUL_LID] THEN ANTS_TAC THENL
     [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      X_GEN_TAC `q:int#int#int` THEN STRIP_TAC THEN
      REWRITE_TAC[REAL_EXP_MONO_LE] THEN
      MP_TAC(SPEC_ALL TTL_FORM_QZ_LARGE_A) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MATCH_MP_TAC(REAL_ARITH
       `&0 <= t * ((Q - d) - (&2 * Q - d) / &4)
        ==> --(t / &2 * (Q - d)) <= --(t / &8 * (&2 * Q - d))`) THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] REAL_LE_TRANS) THEN
    REWRITE_TAC[REAL_ARITH `t / &8 * x = t * x / &8`; REAL_ARITH
     `k2 * y * g * h <= (k1 * e + k2) * y * g * h <=>
      &0 <= k1 * e * y * g * h`] THEN
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    ASM_REWRITE_TAC[REAL_EXP_POS_LE; REAL_LE_POW_2]]);;

(* ------------------------------------------------------------------------- *)
(* The forms with a = 0 and a weight of period N in c. An integer D has at   *)
(* most two square roots b; for each of them the dual sum of the Poisson     *)
(* form has terms of absolute value at most N |g(n y / N)|, and (y / N)      *)
(* times the finite sums of these is at most 3 N: so K = 6.                  *)
(* ------------------------------------------------------------------------- *)

let TTL_SQUARE_ROOTS = prove
 (`!D:int. FINITE {b:int | b pow 2 = D} /\ CARD {b:int | b pow 2 = D} <= 2`,
  MATCH_ACCEPT_TAC TTC_SQUARE_ROOTS);;

let KM_COEFF_DEGENERATE_BOUND = prove
 (`?K. !N W D t z.
        ~(N = 0) /\ (!q. norm(W q) <= &1) /\
        (!a b c. ~(a = &0) ==> W(a,b,c) = Cx(&0)) /\
        (!b c. W(&0,b,c + &N) = W(&0,b,c)) /\
        &0 < t /\ &0 < Im z
        ==> norm(km_coeff W D t z) <= K * &N * exp(--(t * real_of_int D))`,
  EXISTS_TAC `&6` THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[KM_COEFF_DEGENERATE] THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_ABS_EXP] THEN
  REWRITE_TAC[REAL_ARITH
   `e * n <= &6 * N * e <=> n * e <= (&6 * N) * e`] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
  TRANS_TAC REAL_LE_TRANS `&(CARD {b:int | b pow 2 = D}) * &3 * &N` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_NORM_BOUND THEN REWRITE_TAC[TTL_SQUARE_ROOTS] THEN
    X_GEN_TAC `b:int` THEN DISCH_THEN(K ALL_TAC);
    REWRITE_TAC[REAL_ARITH `c * &3 * n <= &6 * n <=> c * n <= &2 * n`] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN
    REWRITE_TAC[REAL_POS; REAL_OF_NUM_LE; TTL_SQUARE_ROOTS]] THEN
  SUBGOAL_THEN `&0 < &N /\ &0 < Im z / &N` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_DIV; REAL_OF_NUM_LT; LT_NZ];
    ALL_TAC] THEN
  ASM_SIMP_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX;
    REAL_ARITH `&0 < x ==> abs x = x`] THEN
  TRANS_TAC REAL_LE_TRANS `Im z / &N * &N * &3 / (Im z / &N)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN
    MAP_EVERY UNDISCH_TAC [`&0 < &N`; `&0 < Im z`] THEN
    CONV_TAC REAL_FIELD] THEN
  MATCH_MP_TAC FAMILY_SUM_NORM_LE THEN
  X_GEN_TAC `v:int->bool` THEN STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS
   `sum v (\n. &N *
               (pi * sqrt pi / (t * sqrt t)) *
               (real_of_int n * Im z / &N) pow 2 *
               exp(--(pi pow 2 * (real_of_int n * Im z / &N) pow 2 / t)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `n:int` THEN DISCH_THEN(K ALL_TAC) THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; NORM_CEXP; RE_MUL_CX;
                RE_MUL_II; IM_CX; REAL_NEG_0; REAL_MUL_RZERO; REAL_EXP_0;
                REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN
    REWRITE_TAC[NORM_POS_LE; REAL_ABS_POS] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`N:num`; `\c:int. (W:int#int#int->complex)(&0,b,c)`;
        `\j:num. real_of_int n * &j / &N`]
       POISSON_PROGRESSION_TRANSFORM_BOUND) THEN
      REWRITE_TAC[] THEN
      MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] REAL_LE_TRANS) THEN
      TRANS_TAC REAL_LE_TRANS `sum (0..N-1) (\j. &1)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC SUM_LE_NUMSEG THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[SUM_CONST_NUMSEG; REAL_MUL_RID; REAL_OF_NUM_LE] THEN
        UNDISCH_TAC `~(N = 0)` THEN ARITH_TAC];
      ASM_SMT_TAC[REAL_LE_MUL; PI_POS_LE; REAL_LE_DIV; SQRT_POS_LE;
        REAL_LE_POW_2; REAL_EXP_POS_LE]];
    GEN_REWRITE_TAC LAND_CONV [SUM_LMUL] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[REAL_POS; REAL_LE_RDIV_EQ] THEN
    GEN_REWRITE_TAC LAND_CONV [REAL_MUL_SYM] THEN
    MATCH_MP_TAC TTL_KM_DUAL_SUM THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The forms with a = 0 and D = 0. A form of discriminant 0 on which the     *)
(* weight does not vanish is (0,0,c) with c <> 0; there Q - D = c^2 / y^2,   *)
(* and for y^2 <= t                                                          *)
(*   (t / 2) c^2 / y^2 >= t / (2 y^2) + c^2 / 2 - 1 / 2.                     *)
(* The finite sums of exp(-(a^2 + b^2 + c^2 / 2)) over triples of integers   *)
(* are at most 4 * 4 * 6.                                                    *)
(* ------------------------------------------------------------------------- *)

let TTL_GAUSSIAN_TRIPLES = prove
 (`!u:int#int#int->bool.
        FINITE u
        ==> sum u (\(i,j,k). exp(--(real_of_int i pow 2 +
                                    real_of_int j pow 2 +
                                    &1 / &2 * real_of_int k pow 2))) <= &96`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`&1`; `&1`; `&1 / &2`; `&0`; `\i:int. &0`; `\(i:int) (j:int). &0`;
    `u:int#int#int->bool`] GAUSSIAN_SUM_INT_TRIPLES_BOUND) THEN
  ASM_REWRITE_TAC[REAL_ADD_RID; REAL_MUL_LID] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[]);;

let KM_COEFF_DEGENERATE_ZERO = prove
 (`?K. !W t z.
        (!q. norm(W q) <= &1) /\
        (!a b c. ~(a = &0) ==> W(a,b,c) = Cx(&0)) /\
        W(&0,&0,&0) = Cx(&0) /\
        &0 < Im z /\ Im z pow 2 <= t
        ==> norm(km_coeff W (&0) t z) <=
            K * exp(--(t / (&2 * Im z pow 2)))`,
  EXISTS_TAC `(&5 / (&2 * pi) * exp(&1 / &2)) * &96` THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[km_coeff] THEN
  MATCH_MP_TAC FAMILY_SUM_NORM_LE THEN
  X_GEN_TAC `u:int#int#int->bool` THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS
   `(&5 / (&2 * pi) * exp(&1 / &2) * exp(--(t / (&2 * Im z pow 2)))) *
    sum u (\(i,j,k). exp(--(real_of_int i pow 2 +
                            real_of_int j pow 2 +
                            &1 / &2 * real_of_int k pow 2)))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[REAL_ARITH
     `(k * e1 * e) * x <= ((k * e1) * &96) * e <=>
      (k * e1 * e) * x <= (k * e1 * e) * &96`] THEN
    ASM_SMT_TAC[REAL_LE_LMUL; TTL_GAUSSIAN_TRIPLES; REAL_LE_DIV; REAL_LE_MUL;
      PI_POS_LE; REAL_EXP_POS_LE]] THEN
  REWRITE_TAC[GSYM SUM_LMUL] THEN MATCH_MP_TAC SUM_LE THEN
  ASM_REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `&0 <= (&5 / (&2 * pi) * exp(&1 / &2) *
           exp(--(t / (&2 * Im z pow 2)))) *
          exp(--(real_of_int a pow 2 + real_of_int b pow 2 +
                 &1 / &2 * real_of_int c pow 2))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_MUL; REAL_EXP_POS_LE; TTL_KAPPA_POS];
    ALL_TAC] THEN
  ASM_CASES_TAC `a:int = &0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC;
    ASM_SIMP_TAC[COMPLEX_MUL_LZERO; COMPLEX_NORM_0]] THEN
  SUBGOAL_THEN `b:int = &0` SUBST_ALL_TAC THENL
   [ASM_SMT_TAC[form_disc; INT_POW_EQ_0];
    ALL_TAC] THEN
  ASM_CASES_TAC `c:int = &0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_NORM_0];
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
  TRANS_TAC REAL_LE_TRANS `&1 * abs(km_schwartz t (&0,&0,c) z)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS];
    ALL_TAC] THEN
  MP_TAC(SPECL [`t:real`; `(&0:int,&0:int,c:int)`; `z:complex`]
    TTL_KM_SCHWARTZ_BOUND) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[REAL_LE_POW_2];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FORM_QZ_SUB_DISC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(&0:int,&0:int,c:int)`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[int_of_num_th; REAL_MUL_LZERO; REAL_MUL_RZERO;
              REAL_ADD_LID; REAL_NEG_0; REAL_EXP_0; REAL_MUL_LID;
              REAL_POW_ZERO; ARITH_EQ] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] REAL_LE_TRANS) THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[TTL_KAPPA_POS; GSYM REAL_EXP_ADD;
    REAL_EXP_MONO_LE] THEN
  SUBGOAL_THEN `?v. &1 <= v /\ t = v * Im z pow 2`
   (X_CHOOSE_THEN `v:real` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))
  THENL
   [EXISTS_TAC `t / Im z pow 2` THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_POW_LT; REAL_MUL_LID] THEN
    UNDISCH_TAC `&0 < Im z` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(v * Im z pow 2) / &2 * (real_of_int c / Im z) pow 2 =
    v * real_of_int c pow 2 / &2 /\
    (v * Im z pow 2) / (&2 * Im z pow 2) = v / &2`
   (fun th -> REWRITE_TAC[th])
  THENL
   [UNDISCH_TAC `&0 < Im z` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH
   `&0 <= (v - &1) * (m - &1)
    ==> --(v * m / &2) <= &1 / &2 + --(v / &2) + --(&1 / &2 * m)`) THEN
  ASM_SIMP_TAC[REAL_LE_MUL; REAL_SUB_LE; TSL_INT_NZ_SQUARE]);;
