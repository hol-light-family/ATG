(* ========================================================================= *)
(* The criterion of Schneider and Lang for a system with integer             *)
(* coefficients and values in a number field Q(theta).                       *)
(*                                                                           *)
(* Purpose: let f 1, ..., f N be functions on an open set u of the complex   *)
(* plane whose derivatives are integer polynomials in f 1, ..., f N          *)
(* (f i' = P i (f), intpoly), such that f 1 = g1 / h1 and f 2 = g2 / h2 on u *)
(* with entire functions g1, h1, g2, h2 of growth exp(C (1 + abs z)^rho),    *)
(* and such that f 1 and f 2 satisfy no polynomial relation with integer     *)
(* coefficients on u. Let theta = r 1 be an algebraic integer of degree d    *)
(* (nf_data d c r). Then the number m of distinct points w 1, ..., w m of u  *)
(* at which all f i take values in Q(theta), written with a common           *)
(* denominator D as integer polynomials of degree < d in theta, is at most   *)
(* 4 rho d (SCHNEIDER_LANG_INTEGER).                                         *)
(*                                                                           *)
(* Proof. Suppose 4 rho d < m. For a large n put L = 2 d m n and T = L n,    *)
(* so that L^2 = 2 d m T. The auxiliary polynomial gives integers x a b, not *)
(* all zero, bounded by X = exp(T log T + c0 T), such that                   *)
(* F = sum_(a,b < L) x a b (f 1)^a (f 2)^b vanishes to order >= T at all     *)
(* the points w k. F is not identically zero on u, so its entire multiple    *)
(* H = (h1 h2)^(L - 1) F is not zero, and there is a least order T' >= T at  *)
(* which a derivative of F does not vanish at some point w k. The Schwarz    *)
(* lemma for H on the disc of radius T'^(1 / (2 rho)) bounds this derivative *)
(* above by X exp(T' log T' - (m / (2 rho)) T' log T' + c2 T'), and the      *)
(* inequality of Liouville bounds it below by                                *)
(* exp(-((d - 1) (log X + T' log T') + c1 T')). Since log X <= T' log T' +   *)
(* c0 T', this gives (m / (2 rho) - 2 d) log T' <= d c0 + c1 + c2, which is  *)
(* false for n large.                                                        *)
(*                                                                           *)
(* Main results: SCHNEIDER_LANG_INTEGER; SLB_ENTIRE_MULTIPLE (the entire     *)
(*   multiple of the auxiliary function), SLB_VANISHING_ORDER (a least order *)
(*   of vanishing at the points), SLB_SCHWARZ_QUOTIENT (the Schwarz lemma    *)
(*   through an entire multiple), SLB_UPPER (the upper bound).               *)
(*                                                                           *)
(* Sources: S. Lang, Introduction to Transcendental Numbers, and S. Lang,    *)
(*   Algebra, Appendix 1 (the theorem of Schneider and Lang);                *)
(*   M. Waldschmidt, Auxiliary functions in transcendental number theory,    *)
(*   Section 3.1.3 (the criterion of Schneider and Lang, Theorem 3.4, and    *)
(*   the sketch of its proof). The bound 4 rho d is the one that this proof  *)
(*   gives with the lemma of Siegel for rational integer unknowns.           *)
(*                                                                           *)
(* Uses: Baker/schneider_lang_schwarz.ml (SCHWARZ_MULTIPLE_ZEROS,            *)
(*   HIGHER_COMPLEX_DERIVATIVE_MUL_ZERO), Baker/schneider_lang_arith.ml      *)
(*   (SCHNEIDER_LANG_AUXILIARY, SCHNEIDER_LANG_LIOUVILLE, SLA_POW_EXP,       *)
(*   SLA_HOLOMORPHIC_12), Multivariate/cauchy.ml                             *)
(*   (HOLOMORPHIC_FUN_EQ_0_ON_CONNECTED,                                     *)
(*   HIGHER_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN).                       *)
(* ========================================================================= *)

needs "Baker/schneider_lang_schwarz.ml";;
needs "Baker/schneider_lang_arith.ml";;

prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* n! <= n^n.                                                                *)
(* ------------------------------------------------------------------------- *)

let SLB_FACT_LE_POW = prove
 (`!n. (&(FACT n):real) <= &n pow n`,
  REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_LE] THEN
  INDUCT_TAC THEN ASM_SMT_TAC[FACT; EXP; LE_MULT_LCANCEL; LE_TRANS;
    EXP_MONO_LE]);;

(* ------------------------------------------------------------------------- *)
(* Clearing the denominators of a monomial in two quotients g1 / h1 and      *)
(* g2 / h2 of degree <= n in each.                                           *)
(* ------------------------------------------------------------------------- *)

let SLB_QUOTIENT_IDENTITY = prove
 (`!g1 h1 g2 h2 n a b.
        ~(h1 = Cx(&0)) /\ ~(h2 = Cx(&0)) /\ a <= n /\ b <= n
        ==> (h1 * h2) pow n * ((g1 / h1) pow a * (g2 / h2) pow b) =
            g1 pow a * h1 pow (n - a) * g2 pow b * h2 pow (n - b)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(h1:complex) pow n = h1 pow a * h1 pow (n - a) /\
    (h2:complex) pow n = h2 pow b * h2 pow (n - b)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[COMPLEX_POW_ADD];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[COMPLEX_POW_MUL; COMPLEX_POW_DIV] THEN
  SUBGOAL_THEN `~(h1 pow a = Cx(&0)) /\ ~(h2 pow b = Cx(&0))` MP_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_POW_EQ_0]; CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The entire multiple of the auxiliary function. If f1 = g1 / h1 and        *)
(* f2 = g2 / h2 on u with entire g1, h1, g2, h2, then                        *)
(*   H = sum_(a,b <= L - 1) x a b g1^a h1^(L - 1 - a) g2^b h2^(L - 1 - b)    *)
(* is entire, H = (h1 h2)^(L - 1) F on u for                                 *)
(* F = sum_(a,b <= L - 1) x a b f1^a f2^b, and abs(H z) <= L^2 X M^(2(L-1))  *)
(* where the four functions are bounded by M at z and the x a b by X.        *)
(* ------------------------------------------------------------------------- *)

let SLB_ENTIRE_MULTIPLE = prove
 (`!g1 h1 g2 h2 (f1:complex->complex) f2 u (x:num->num->real) L.
        g1 holomorphic_on (:complex) /\ h1 holomorphic_on (:complex) /\
        g2 holomorphic_on (:complex) /\ h2 holomorphic_on (:complex) /\
        1 <= L /\
        (!z. z IN u
             ==> ~(h1 z = Cx(&0)) /\ ~(h2 z = Cx(&0)) /\
                 f1 z = g1 z / h1 z /\ f2 z = g2 z / h2 z)
        ==> ?H. H holomorphic_on (:complex) /\
                (!z. z IN u
                     ==> H z = (h1 z * h2 z) pow (L - 1) *
                               vsum (0..L-1) (\a. vsum (0..L-1)
                                 (\b. Cx(x a b) *
                                      f1 z pow a * f2 z pow b))) /\
                (!z M X. norm(g1 z) <= M /\ norm(h1 z) <= M /\
                         norm(g2 z) <= M /\ norm(h2 z) <= M /\
                         (!a b. abs(x a b) <= X)
                         ==> norm(H z) <=
                             &L pow 2 * X * M pow (2 * (L - 1)))`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `\z. vsum (0..L-1) (\a. vsum (0..L-1)
          (\b. Cx(x a b) *
               (g1:complex->complex) z pow a *
               (h1:complex->complex) z pow (L - 1 - a) *
               (g2:complex->complex) z pow b *
               (h2:complex->complex) z pow (L - 1 - b)))` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REPEAT(MATCH_MP_TAC HOLOMORPHIC_ON_VSUM THEN
           REWRITE_TAC[FINITE_NUMSEG] THEN GEN_TAC THEN DISCH_TAC) THEN
    REPEAT(MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[HOLOMORPHIC_ON_CONST; HOLOMORPHIC_ON_POW];
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
    MAP_EVERY (fun v -> MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC v THEN
                        STRIP_TAC THEN REWRITE_TAC[]) [`a:num`; `b:num`] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`(g1:complex->complex) z`; `(h1:complex->complex) z`;
      `(g2:complex->complex) z`; `(h2:complex->complex) z`;
      `L - 1`; `a:num`; `b:num`] SLB_QUOTIENT_IDENTITY) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS
   `sum (0..L-1) (\a:num. sum (0..L-1)
        (\b:num. X * M pow (2 * (L - 1))))` THEN
  CONJ_TAC THENL
   [MAP_EVERY (fun v -> MATCH_MP_TAC VSUM_NORM_LE THEN
      REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN X_GEN_TAC v THEN STRIP_TAC)
     [`a:num`; `b:num`] THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_POW; COMPLEX_NORM_CX] THEN
    SUBGOAL_THEN
     `M pow (2 * (L - 1)) =
      M pow a * M pow (L - 1 - a) * M pow b * M pow (L - 1 - b)`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM REAL_POW_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    REPEAT(MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC) THEN
    ASM_SMT_TAC[REAL_POW_LE; NORM_POS_LE; REAL_POW_LE2;
      REAL_LE_MUL];
    ASM_SIMP_TAC[SUM_CONST_NUMSEG; SUB_ADD; SUB_0; REAL_POW_2; REAL_MUL_ASSOC;
      REAL_LE_REFL]]);;

(* ------------------------------------------------------------------------- *)
(* A function q, holomorphic on an open set u, with an entire multiple       *)
(* H = p q on u (p holomorphic on u). At a point z of u where the            *)
(* derivatives of q of order < n vanish, those of H vanish too, and the      *)
(* derivative of H of order n is p(z) times that of q.                       *)
(* ------------------------------------------------------------------------- *)

let SLB_MULTIPLE_DERIVATIVES = prove
 (`!(q:complex->complex) H p u n z.
        open u /\ q holomorphic_on u /\ p holomorphic_on u /\
        H holomorphic_on (:complex) /\
        (!z. z IN u ==> H z = p z * q z) /\ z IN u /\
        (!t. t < n ==> higher_complex_derivative t q z = Cx(&0))
        ==> (!t. t < n ==> higher_complex_derivative t H z = Cx(&0)) /\
            higher_complex_derivative n H z =
            p z * higher_complex_derivative n q z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!t. higher_complex_derivative t H z =
        higher_complex_derivative t (\w:complex. p w * q w) z`
   (fun th -> REWRITE_TAC[th])
  THENL
   [ASM_SMT_TAC[HIGHER_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN;
     HOLOMORPHIC_ON_MUL; HOLOMORPHIC_ON_SUBSET];
    MATCH_MP_TAC HIGHER_COMPLEX_DERIVATIVE_MUL_ZERO THEN ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* If H is not identically zero, the derivatives of q cannot all vanish at   *)
(* the points w 1, ..., w m of u (m >= 1): otherwise all derivatives of the  *)
(* entire function H vanish at w 1. So there is a least order n at which     *)
(* some derivative of q at some point w k is not zero.                       *)
(* ------------------------------------------------------------------------- *)

let SLB_VANISHING_ORDER = prove
 (`!(q:complex->complex) H p u m (w:num->complex).
        open u /\ q holomorphic_on u /\ p holomorphic_on u /\
        H holomorphic_on (:complex) /\
        (!z. z IN u ==> H z = p z * q z) /\
        1 <= m /\ (!k. k IN 1..m ==> w k IN u) /\
        (?z. z IN u /\ ~(p z = Cx(&0)) /\ ~(q z = Cx(&0)))
        ==> ?n k. k IN 1..m /\
                  ~(higher_complex_derivative n q (w k) = Cx(&0)) /\
                  !t j. t < n /\ j IN 1..m
                        ==> higher_complex_derivative t q (w j) = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?n k. k IN 1..m /\
          ~(higher_complex_derivative n q ((w:num->complex) k) = Cx(&0))`
  MP_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
    DISCH_THEN(ASSUME_TAC o REWRITE_RULE
     [NOT_EXISTS_THM; TAUT `~(a /\ ~b) <=> a ==> b`]) THEN
    SUBGOAL_THEN
     `!n. higher_complex_derivative n H ((w:num->complex) 1) = Cx(&0)`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      MP_TAC(ISPECL
       [`q:complex->complex`; `H:complex->complex`; `p:complex->complex`;
        `u:complex->bool`; `n:num`; `(w:num->complex) 1`]
       SLB_MULTIPLE_DERIVATIVES) THEN
      ASM_SIMP_TAC[COMPLEX_MUL_RZERO; IN_NUMSEG; LE_REFL];
      ALL_TAC] THEN
    ASM_SMT_TAC[HOLOMORPHIC_FUN_EQ_0_ON_CONNECTED; OPEN_UNIV; CONNECTED_UNIV;
      COMPLEX_ENTIRE];
    ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Schwarz lemma for q through its entire multiple H: if q vanishes to   *)
(* order >= n at the distinct points w 1, ..., w m of the disc of radius     *)
(* R / 2 and abs(H) <= B on the circle of radius R, then                     *)
(*   abs(p(w k)) abs(q^(n)(w k)) <= n! B (2 / R)^(m n)                       *)
(*                                 prod_(i <> k) abs(w k - w i)^n.           *)
(* ------------------------------------------------------------------------- *)

let SLB_SCHWARZ_QUOTIENT = prove
 (`!(q:complex->complex) H p u m (w:num->complex) n R B k.
        open u /\ q holomorphic_on u /\ p holomorphic_on u /\
        H holomorphic_on (:complex) /\
        (!z. z IN u ==> H z = p z * q z) /\
        (!i. i IN 1..m ==> w i IN u) /\
        (!i j. i IN 1..m /\ j IN 1..m /\ w i = w j ==> i = j) /\
        &0 < R /\ (!i. i IN 1..m ==> norm(w i) <= R / &2) /\
        (!t j. t < n /\ j IN 1..m
               ==> higher_complex_derivative t q (w j) = Cx(&0)) /\
        (!z. norm z = R ==> norm(H z) <= B) /\
        k IN 1..m
        ==> norm(p(w k)) * norm(higher_complex_derivative n q (w k)) <=
            &(FACT n) * B * (&2 / R) pow (m * n) *
            product ((1..m) DELETE k) (\i. norm(w k - w i)) pow n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM COMPLEX_NORM_MUL] THEN
  SUBGOAL_THEN
   `!i. i IN 1..m
        ==> (!t. t < n ==> higher_complex_derivative t H (w i) = Cx(&0)) /\
            higher_complex_derivative n H ((w:num->complex) i) =
            p (w i) * higher_complex_derivative n q (w i)`
  (LABEL_TAC "mult") THENL
   [ASM_SMT_TAC[SLB_MULTIPLE_DERIVATIVES];
    USE_THEN "mult" (SUBST1_TAC o SYM o CONJUNCT2 o
      C MATCH_MP (ASSUME `k IN 1..m`)) THEN
    MATCH_MP_TAC SCHWARZ_MULTIPLE_ZEROS THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A common bound, at least 1, for finitely many real numbers.               *)
(* ------------------------------------------------------------------------- *)

let SLB_FINITE_BOUND = prove
 (`!(f:num->real) m. ?B. &1 <= B /\ !i. i IN 1..m ==> f i <= B`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`f:num->real`; `1..m`] UPPER_BOUND_FINITE_SET_REAL) THEN
  ASM_SMT_TAC[FINITE_NUMSEG]);;

(* ------------------------------------------------------------------------- *)
(* The radius R = n^(1 / (2 rho)): R^rho = sqrt n, and R >= 2 W as soon as   *)
(* n >= (2 W)^(2 rho).                                                       *)
(* ------------------------------------------------------------------------- *)

let SLB_RADIUS = prove
 (`!rho W n.
        &0 < rho /\ &1 <= W /\ 1 <= n /\ (&2 * W) rpow (&2 * rho) <= &n
        ==> &2 * W <= &n rpow inv(&2 * rho) /\
            (&n rpow inv(&2 * rho)) rpow rho = sqrt(&n) /\
            log(&n rpow inv(&2 * rho)) = inv(&2 * rho) * log(&n)`,
  REPEAT STRIP_TAC THENL
   [TRANS_TAC REAL_LE_TRANS
     `((&2 * W) rpow (&2 * rho)) rpow inv(&2 * rho)` THEN
    ASM_SMT_TAC[RPOW_RPOW; REAL_MUL_RINV; RPOW_POW; RPOW_LE2; RPOW_POS_LE;
      REAL_LE_INV_EQ];
    SIMP_TAC[RPOW_RPOW; REAL_POS] THEN
    SUBGOAL_THEN `inv(&2 * rho) * rho = &1 / &2` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < rho` THEN CONV_TAC REAL_FIELD;
      SIMP_TAC[RPOW_SQRT; REAL_POS]];
    ASM_SMT_TAC[LOG_RPOW]]);;

(* ------------------------------------------------------------------------- *)
(* Two steps of real arithmetic: a product of six nonnegative factors        *)
(* bounded factor by factor, and division by a positive number.              *)
(* ------------------------------------------------------------------------- *)

let SLB_PRODUCT_BOUND = prove
 (`!p1 p2 p3 p4 p5 p6 e1 e2 e3 e4 e5 e6 (x:real).
        &0 <= p1 /\ p1 <= e1 /\ &0 <= p2 /\ p2 <= e2 /\
        &0 <= p3 /\ p3 <= e3 /\ &0 <= p4 /\ p4 <= e4 /\
        &0 <= p5 /\ p5 <= e5 /\ &0 <= p6 /\ p6 <= e6 /\ &0 <= x
        ==> p1 * p2 * (p3 * x * p4) * p5 * p6 <=
            x * e1 * e2 * e3 * e4 * e5 * e6`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(x:real) * e1 * e2 * e3 * e4 * e5 * e6 =
    e1 * e2 * (e3 * x * e4) * e5 * e6`
  SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LE_MUL2; REAL_LE_MUL]);;

let SLB_DIVIDE = prove
 (`!q N r. &0 < q /\ q * N <= r ==> N <= inv q * r`,
  MESON_TAC[REAL_LE_RDIV_EQ; real_div; REAL_MUL_SYM]);;

(* ------------------------------------------------------------------------- *)
(* The auxiliary function is holomorphic where f1 and f2 are.                *)
(* ------------------------------------------------------------------------- *)

let SLB_AUXILIARY_HOLOMORPHIC = prove
 (`!(f1:complex->complex) f2 u (x:num->num->real) L.
        f1 holomorphic_on u /\ f2 holomorphic_on u
        ==> (\z. vsum (0..L-1) (\a. vsum (0..L-1)
                   (\b. Cx(x a b) * f1 z pow a * f2 z pow b)))
            holomorphic_on u`,
  REPEAT STRIP_TAC THEN
  REPEAT(MATCH_MP_TAC HOLOMORPHIC_ON_VSUM THEN REWRITE_TAC[FINITE_NUMSEG] THEN
         GEN_TAC THEN DISCH_TAC) THEN
  ASM_SIMP_TAC[HOLOMORPHIC_ON_MUL; HOLOMORPHIC_ON_CONST; HOLOMORPHIC_ON_POW]);;

(* ------------------------------------------------------------------------- *)
(* The upper bound. Let F = sum_(a,b <= L - 1) x a b f1^a f2^b with real     *)
(* coefficients bounded by X vanish to order >= n at the distinct points     *)
(* w 1, ..., w m of u, with L^2 <= K n and n large. With R = n^(1/(2 rho))   *)
(* the entire multiple H of F is bounded on the circle of radius R by        *)
(* L^2 X exp(2 (L - 1) abs(C) (1 + R)^rho), where (1 + R)^rho <= 2^rho       *)
(* sqrt n and (L - 1) sqrt n <= sqrt K n, and the Schwarz lemma gives        *)
(*   abs(F^(n)(w k)) <= abs(h1 h2 (w k))^-(L - 1) n! L^2 X                   *)
(*        exp(2 abs(C) 2^rho sqrt K n) (2 / R)^(m n) delta^n,                *)
(* delta the product of the distances from w k to the other points. Since    *)
(* n! <= n^n and (2 / R)^(m n) = exp(m n log 2 - (m / (2 rho)) n log n),     *)
(* this is at most X exp(n log n - (m / (2 rho)) n log n + c2 n) with a      *)
(* constant c2 that depends on the functions, the points and K only.         *)
(* ------------------------------------------------------------------------- *)

let SLB_UPPER = prove
 (`!g1 h1 g2 h2 (f1:complex->complex) f2 u rho C m (w:num->complex) K.
        g1 holomorphic_on (:complex) /\ h1 holomorphic_on (:complex) /\
        g2 holomorphic_on (:complex) /\ h2 holomorphic_on (:complex) /\
        (!z. norm(g1 z) <= exp(C * (&1 + norm z) rpow rho) /\
             norm(h1 z) <= exp(C * (&1 + norm z) rpow rho) /\
             norm(g2 z) <= exp(C * (&1 + norm z) rpow rho) /\
             norm(h2 z) <= exp(C * (&1 + norm z) rpow rho)) /\
        open u /\ f1 holomorphic_on u /\ f2 holomorphic_on u /\
        (!z. z IN u
             ==> ~(h1 z = Cx(&0)) /\ ~(h2 z = Cx(&0)) /\
                 f1 z = g1 z / h1 z /\ f2 z = g2 z / h2 z) /\
        &0 < rho /\
        (!k. k IN 1..m ==> w k IN u) /\
        (!j k. j IN 1..m /\ k IN 1..m /\ w j = w k ==> j = k)
        ==> ?c2 n0.
              !L n x X k.
                 1 <= L /\ L * L <= K * n /\ n0 <= n /\
                 (!a b. abs(x a b) <= X) /\ k IN 1..m /\
                 (!t j. t < n /\ j IN 1..m
                        ==> higher_complex_derivative t
                              (\z. vsum (0..L-1) (\a. vsum (0..L-1)
                                 (\b. Cx(x a b) * f1 z pow a * f2 z pow b)))
                              (w j) = Cx(&0))
                 ==> norm(higher_complex_derivative n
                            (\z. vsum (0..L-1) (\a. vsum (0..L-1)
                               (\b. Cx(x a b) * f1 z pow a * f2 z pow b)))
                            (w k)) <=
                     X * exp(&n * log(&n) -
                             &m / (&2 * rho) * &n * log(&n) + c2 * &n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_CHOOSE_THEN `W:real` STRIP_ASSUME_TAC
   (ISPECL [`\i. norm((w:num->complex) i)`; `m:num`] SLB_FINITE_BOUND) THEN
  X_CHOOSE_THEN `Hh:real` STRIP_ASSUME_TAC
   (ISPECL [`\i. inv(norm((h1:complex->complex) (w i) *
                          h2 ((w:num->complex) i)))`;
            `m:num`] SLB_FINITE_BOUND) THEN
  X_CHOOSE_THEN `Dl:real` STRIP_ASSUME_TAC
   (ISPECL [`\i. product ((1..m) DELETE i)
                         (\j. norm((w:num->complex) i - w j))`;
            `m:num`] SLB_FINITE_BOUND) THEN
  RULE_ASSUM_TAC BETA_RULE THEN
  X_CHOOSE_TAC `n1:num` (SPEC `(&2 * W) rpow (&2 * rho)` REAL_ARCH_SIMPLE) THEN
  MAP_EVERY EXISTS_TAC
   [`&K + &2 * abs C * &2 rpow rho * sqrt(&K) + &m * log(&2) + log Dl +
     &K * log Hh`;
    `n1 + 1`] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  ABBREV_TAC `R = &n rpow inv(&2 * rho)` THEN
  MP_TAC(SPEC_ALL SLB_RADIUS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[];
    STRIP_TAC] THEN
  SUBGOAL_THEN
   `1 <= n /\ &0 < &n /\ &1 <= &n /\ &0 <= log(&n) /\
    &0 < R /\ &1 <= R /\ &0 <= X /\ (w:num->complex) k IN u`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[LOG_POS]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL SLB_ENTIRE_MULTIPLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `H:complex->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "Heq") (LABEL_TAC "Hbd")))) THEN
  ABBREV_TAC `M = exp(abs C * (&2 rpow rho * sqrt(&n)))` THEN
  SUBGOAL_THEN
   `!z:complex. norm z = R ==> exp(C * (&1 + norm z) rpow rho) <= M`
  (LABEL_TAC "circle") THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN EXPAND_TAC "M" THEN
    ASM_REWRITE_TAC[REAL_EXP_MONO_LE] THEN
    TRANS_TAC REAL_LE_TRANS `abs C * (&1 + R) rpow rho` THEN
    ASM_SMT_TAC[RPOW_POS_LE; REAL_LE_LMUL; RPOW_MUL; RPOW_LE2];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\z:complex. vsum (0..L-1) (\a. vsum (0..L-1)
        (\b. Cx((x:num->num->real) a b) *
             (f1:complex->complex) z pow a * (f2:complex->complex) z pow b))`;
    `H:complex->complex`;
    `\z:complex. ((h1:complex->complex) z * (h2:complex->complex) z) pow
                 (L - 1)`;
    `u:complex->bool`; `m:num`; `w:num->complex`; `n:num`; `R:real`;
    `&L pow 2 * X * M pow (2 * (L - 1))`; `k:num`] SLB_SCHWARZ_QUOTIENT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SLB_AUXILIARY_HOLOMORPHIC THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC HOLOMORPHIC_ON_POW THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN ASM_SMT_TAC[HOLOMORPHIC_ON_SUBSET];
      ASM_SMT_TAC[];
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_NORM_POW] THEN
  ABBREV_TAC
   `qk = norm((h1:complex->complex) (w k) * h2 ((w:num->complex) k))` THEN
  SUBGOAL_THEN `&0 < qk /\ inv qk <= Hh` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "qk" THEN ASM_SIMP_TAC[COMPLEX_NORM_NZ; COMPLEX_ENTIRE];
    ALL_TAC] THEN
  DISCH_TAC THEN
  TRANS_TAC REAL_LE_TRANS
   `inv qk pow (L - 1) *
    &(FACT n) * (&L pow 2 * X * M pow (2 * (L - 1))) *
    (&2 / R) pow (m * n) *
    product ((1..m) DELETE k) (\i. norm((w:num->complex) k - w i)) pow n` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_POW_INV; SLB_DIVIDE; REAL_POW_LT];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `X * exp(&(K * n) * log Hh) * exp(&n * log(&n)) * exp(&K * &n) *
    exp((&2 * abs C * &2 rpow rho * sqrt(&K)) * &n) *
    exp(&(m * n) * (log(&2) - inv(&2 * rho) * log(&n))) *
    exp(&n * log Dl)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SLB_PRODUCT_BOUND THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[REAL_POW_LE; REAL_LE_INV_EQ; REAL_LT_IMP_LE];
      TRANS_TAC REAL_LE_TRANS `Hh pow (L - 1)` THEN ASM_SMT_TAC[REAL_POW_LE2;
        REAL_LE_INV_EQ; REAL_POW_MONO;
        SLA_POW_EXP];
      REWRITE_TAC[REAL_POS];
      ASM_SIMP_TAC[GSYM SLA_POW_EXP; SLB_FACT_LE_POW];
      REWRITE_TAC[REAL_LE_POW_2];
      ASM_SMT_TAC[REAL_OF_NUM_MUL;
        REAL_OF_NUM_LE; REAL_EXP_LE_X];
      EXPAND_TAC "M" THEN SIMP_TAC[REAL_POW_LE; REAL_EXP_POS_LE];
      EXPAND_TAC "M" THEN REWRITE_TAC[GSYM REAL_EXP_N; REAL_EXP_MONO_LE] THEN
      SUBGOAL_THEN `&(L - 1) * sqrt(&n) <= sqrt(&K) * &n` ASSUME_TAC THENL
       [TRANS_TAC REAL_LE_TRANS `&L * sqrt(&n)` THEN CONJ_TAC THENL
         [ASM_SMT_TAC[SQRT_POS_LE];
          ALL_TAC] THEN
        TRANS_TAC REAL_LE_TRANS `(sqrt(&K) * sqrt(&n)) * sqrt(&n)` THEN
        CONJ_TAC THENL
         [ASM_SMT_TAC[REAL_LE_RMUL; SQRT_MUL;
           REAL_LE_RSQRT; REAL_OF_NUM_MUL; REAL_OF_NUM_LE];
          SIMP_TAC[GSYM REAL_MUL_ASSOC; GSYM REAL_POW_2; SQRT_POW_2; REAL_POS;
            REAL_LE_REFL]];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `&0 <= (&2 * abs C * &2 rpow rho) *
              (sqrt(&K) * &n - &(L - 1) * sqrt(&n))`
      MP_TAC THENL
       [ASM_SMT_TAC[REAL_LE_MUL; RPOW_POS_LE];
        REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN REAL_ARITH_TAC];
      ASM_SMT_TAC[REAL_POW_LE; REAL_LE_DIV];
      ASM_SMT_TAC[REAL_LT_DIV; SLA_POW_EXP; LOG_DIV];
      MATCH_MP_TAC REAL_POW_LE THEN MATCH_MP_TAC PRODUCT_POS_LE THEN
      SIMP_TAC[FINITE_DELETE; FINITE_NUMSEG; NORM_POS_LE];
      ASM_SMT_TAC[REAL_POW_LE2; PRODUCT_POS_LE; FINITE_DELETE;
        FINITE_NUMSEG; NORM_POS_LE; SLA_POW_EXP];
      ASM_REWRITE_TAC[]];
    REWRITE_TAC[GSYM REAL_EXP_ADD] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_REWRITE_TAC[REAL_EXP_MONO_LE; GSYM REAL_OF_NUM_MUL; real_div] THEN
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The theorem. The hypothesis of independence is used once, in the form:    *)
(* an integer polynomial in f 1 and f 2 with a nonzero coefficient is not    *)
(* identically zero on u. The parameters are L = 2 d m n and T = L n; the    *)
(* least order T' >= T of a nonzero derivative comes from                    *)
(* SLB_VANISHING_ORDER, the two bounds from SLB_UPPER (with K = 2 d m) and   *)
(* SCHNEIDER_LANG_LIOUVILLE, and with eps = m / (2 rho) - 2 d > 0 and        *)
(* c4 = d c0 + c1 + c2 they give T' (eps log T' - c4) <= 0, against the      *)
(* choice of n with c4 < eps log n.                                          *)
(* ------------------------------------------------------------------------- *)

let SCHNEIDER_LANG_INTEGER = prove
 (`!d c (r:num->complex) N (f:num->complex->complex) u g1 h1 g2 h2 rho C
   p s0 (P:num->(num->complex)->complex) D m (w:num->complex).
     nf_data d c r /\ 2 <= N /\ open u /\ &0 < rho /\
     g1 holomorphic_on (:complex) /\ h1 holomorphic_on (:complex) /\
     g2 holomorphic_on (:complex) /\ h2 holomorphic_on (:complex) /\
     (!z. norm(g1 z) <= exp(C * (&1 + norm z) rpow rho) /\
          norm(h1 z) <= exp(C * (&1 + norm z) rpow rho) /\
          norm(g2 z) <= exp(C * (&1 + norm z) rpow rho) /\
          norm(h2 z) <= exp(C * (&1 + norm z) rpow rho)) /\
     (!z. z IN u
          ==> ~(h1 z = Cx(&0)) /\ ~(h2 z = Cx(&0)) /\
              f 1 z = g1 z / h1 z /\ f 2 z = g2 z / h2 z) /\
     (!i. i IN 1..N ==> intpoly (1..N) p s0 (P i)) /\
     (!i z. i IN 1..N /\ z IN u
            ==> (f i has_complex_derivative P i (\r. f r z)) (at z)) /\
     (!n x. (!a b. integer(x a b)) /\
            (!z. z IN u
                 ==> vsum (0..n) (\a. vsum (0..n)
                       (\b. Cx(x a b) * f 1 z pow a * f 2 z pow b)) =
                     Cx(&0))
            ==> !a b. a <= n /\ b <= n ==> x a b = &0) /\
     integer D /\ ~(D = &0) /\
     (!k. k IN 1..m ==> w k IN u) /\
     (!j k. j IN 1..m /\ k IN 1..m /\ w j = w k ==> j = k) /\
     (!k i. k IN 1..m /\ i IN 1..N
            ==> ?q. (!j. integer(q j)) /\
                    Cx D * f i (w k) =
                    vsum (0..d - 1) (\j. Cx(q j) * r 1 pow j))
     ==> &m <= &4 * rho * &d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
  SUBGOAL_THEN `1 <= d` ASSUME_TAC THENL
   [ASM_MESON_TAC[nf_data]; ALL_TAC] THEN
  SUBGOAL_THEN `1 <= m` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL SLA_HOLOMORPHIC_12) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(SPEC_ALL SCHNEIDER_LANG_AUXILIARY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "aux"))) THEN
  MP_TAC(SPEC_ALL SCHNEIDER_LANG_LIOUVILLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c1:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "liou"))) THEN
  MP_TAC(INST
   [`(f:num->complex->complex) 1`,`f1:complex->complex`;
    `(f:num->complex->complex) 2`,`f2:complex->complex`; `2 * d * m`,`K:num`]
   (SPEC_ALL SLB_UPPER)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c2:real`
   (X_CHOOSE_THEN `n0:num` (LABEL_TAC "upper"))) THEN
  UNDISCH_THEN
   `!j k. j IN 1..m /\ k IN 1..m /\ (w:num->complex) j = w k ==> j = k`
   (K ALL_TAC) THEN
  ABBREV_TAC `eps = &m / (&2 * rho) - &2 * &d` THEN
  SUBGOAL_THEN `&0 < eps` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_SUB_LT; REAL_LT_RDIV_EQ];
    ALL_TAC] THEN
  ABBREV_TAC `c4 = &d * c0 + c1 + c2` THEN
  SUBGOAL_THEN `?n. 1 <= n /\ n0 <= n /\ c4 < eps * log(&n)`
  STRIP_ASSUME_TAC THENL
   [X_CHOOSE_TAC `n1:num` (SPEC `exp(c4 / eps)` REAL_ARCH_SIMPLE) THEN
    EXISTS_TAC `n0 + n1 + 1` THEN
    ASM_SMT_TAC[LOG_EXP; LOG_MONO_LT_IMP; REAL_EXP_POS_LT; REAL_LT_LDIV_EQ];
    ALL_TAC] THEN
  ABBREV_TAC `L = 2 * d * m * n` THEN
  ABBREV_TAC `t0 = L * n` THEN
  SUBGOAL_THEN
   `1 <= L /\ 1 <= t0 /\ L <= t0 /\ n <= t0 /\ L * L = (2 * d * m) * t0`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `1 <= L` ASSUME_TAC THENL
     [ASM_SMT_TAC[MULT_EQ_0]; EXPAND_TAC "t0"] THEN
    ASM_SIMP_TAC[MESON[LE_MULT2; MULT_CLAUSES; LE_REFL]
     `1 <= a /\ 1 <= b ==> 1 <= a * b /\ a <= a * b /\ b <= a * b`] THEN
    MAP_EVERY EXPAND_TAC ["t0"; "L"] THEN CONV_TAC NUM_RING;
    ALL_TAC] THEN
  USE_THEN "aux" (MP_TAC o SPECL [`t0:num`; `L:num`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[GSYM MULT_ASSOC; LE_REFL]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:num->num->real`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2
       (X_CHOOSE_THEN `a0:num` (X_CHOOSE_THEN `b0:num` STRIP_ASSUME_TAC))
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "van"))))) THEN
  ABBREV_TAC `lx = &t0 * log(&t0) + c0 * &t0` THEN
  ABBREV_TAC `X = exp lx` THEN
  SUBGOAL_THEN `&0 < &t0 /\ &0 <= log(&t0) /\ &0 <= lx /\ &1 <= X`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT
     `a /\ b /\ (a /\ b ==> c) /\ (c ==> d) ==> a /\ b /\ c /\ d`) THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC;
      MATCH_MP_TAC LOG_POS THEN ASM_REWRITE_TAC[REAL_OF_NUM_LE];
      ASM_SMT_TAC[REAL_LE_ADD; REAL_LE_MUL; REAL_LT_IMP_LE];
      DISCH_TAC THEN EXPAND_TAC "X" THEN
      MP_TAC(SPEC `lx:real` REAL_EXP_LE_X) THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM CONTRAPOS_THM] o
    SPECL [`L - 1`; `x:num->num->real`]) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[ARITH_RULE `a < L ==> a <= L - 1`]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `z0:complex` STRIP_ASSUME_TAC o REWRITE_RULE
   [ASSUME `!a b. integer((x:num->num->real) a b)`; NOT_FORALL_THM;
    NOT_IMP]) THEN
  MP_TAC(INST
   [`(f:num->complex->complex) 1`,`f1:complex->complex`;
    `(f:num->complex->complex) 2`,`f2:complex->complex`]
   (SPEC_ALL SLB_ENTIRE_MULTIPLE)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `H:complex->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  MP_TAC(BETA_RULE(ISPECL
   [`\z:complex. vsum (0..L-1) (\a. vsum (0..L-1)
        (\b. Cx((x:num->num->real) a b) *
             (f:num->complex->complex) 1 z pow a * f 2 z pow b))`;
    `H:complex->complex`;
    `\z:complex. ((h1:complex->complex) z * (h2:complex->complex) z) pow
                 (L - 1)`;
    `u:complex->bool`; `m:num`; `w:num->complex`] SLB_VANISHING_ORDER)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SLB_AUXILIARY_HOLOMORPHIC THEN ASM_REWRITE_TAC[ETA_AX];
      MATCH_MP_TAC HOLOMORPHIC_ON_POW THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN CONJ_TAC THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN EXISTS_TAC `(:complex)` THEN
      ASM_REWRITE_TAC[SUBSET_UNIV];
      EXISTS_TAC `z0:complex` THEN
      ASM_SIMP_TAC[COMPLEX_POW_EQ_0; COMPLEX_ENTIRE]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t1:num`
   (X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `t0 <= t1` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
    REMOVE_THEN "van" (MP_TAC o SPECL [`k:num`; `t1:num`]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "liou" (MP_TAC o SPECL
   [`t1:num`; `L:num`; `x:num->num->real`; `X:real`; `k:num`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REMOVE_THEN "upper" (MP_TAC o SPECL
   [`L:num`; `t1:num`; `x:num->num->real`; `X:real`; `k:num`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[LE_MULT_LCANCEL] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH
   `~(lo <= up) ==> (N:real) <= up ==> lo <= N ==> F`) THEN
  EXPAND_TAC "X" THEN
  REWRITE_TAC[LOG_EXP; GSYM REAL_EXP_ADD; REAL_EXP_MONO_LE] THEN
  SUBGOAL_THEN
   `&0 < &t1 /\ &0 <= log(&t1) /\ log(&n) <= log(&t1) /\
    lx <= &t1 * log(&t1) + c0 * &t1`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < &n /\ &n <= &t0 /\ &t0 <= &t1 /\ &1 <= &t1`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_LT; REAL_OF_NUM_LE] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `log(&t0) <= log(&t1)` ASSUME_TAC THENL
     [MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      ASM_SIMP_TAC[LOG_POS];
      MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REAL_ARITH_TAC;
      EXPAND_TAC "lx" THEN MATCH_MP_TAC REAL_LE_ADD2 THEN
      ASM_SMT_TAC[REAL_LE_MUL2; REAL_POS; REAL_LE_LMUL; REAL_LT_IMP_LE]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&d * lx <= &d * (&t1 * log(&t1) + c0 * &t1)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_POS]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &t1 * (eps * log(&t1) - c4)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[REAL_SUB_LT] THEN
    TRANS_TAC REAL_LTE_TRANS `eps * log(&n)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  MAP_EVERY EXPAND_TAC ["eps"; "c4"] THEN REAL_ARITH_TAC);;
