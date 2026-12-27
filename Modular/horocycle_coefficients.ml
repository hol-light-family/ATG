(* ========================================================================= *)
(* Fourier coefficients on horocycles: the coefficients of a function on the *)
(* upper half-plane along the horizontal lines Im z = y, for functions that  *)
(* need not be holomorphic, and the definition of the hyperbolic Laplacian   *)
(* of weight k.                                                              *)
(*                                                                           *)
(*   continuously_differentiable n s f                                       *)
(*                      f:real^M->real^N is n times continuously             *)
(*                      differentiable on s: for n = 0, f continuous_on s;   *)
(*                      for n + 1, f is differentiable at every point of s   *)
(*                      and all the functions                                *)
(*                      \x. frechet_derivative f (at x) h are n times        *)
(*                      continuously differentiable on s. It is meant for    *)
(*                      open s, where the first condition is                 *)
(*                      f differentiable_on s.                               *)
(*   hyperbolic_laplacian k f z                                              *)
(*                      = -y^2 (f_xx + f_yy) + i k y f_x at z = x + i y,     *)
(*                      the Laplacian of weight k (k real) of                *)
(*                      f:complex->complex.                                  *)
(*   horocycle_coefficient f m y                                             *)
(*                      = integral over 0 <= x <= 1 of                       *)
(*                      f(x + i y) exp(-2 pi i m x), for an integer m.       *)
(*                                                                           *)
(* The partial derivatives of f:complex->complex have no constants of their  *)
(* own: f_x(z) is frechet_derivative f (at z) (Cx(&1)) and f_y(z) is         *)
(* frechet_derivative f (at z) ii; they are the derivatives of f along the   *)
(* horizontal and the vertical line through z                                *)
(* (HAS_VECTOR_DERIVATIVE_FRECHET_DERIVATIVE_CX, _II).                       *)
(*                                                                           *)
(* Main results, for f continuous on the upper half-plane and y > 0; "of     *)
(* period 1" is !z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z:            *)
(*                                                                           *)
(*   HAS_INTEGRAL_HOROCYCLE_COEFFICIENT, HOROCYCLE_COEFFICIENT_LMUL,         *)
(*     HOROCYCLE_COEFFICIENT_EQ, HOROCYCLE_COEFFICIENT_BOUND: the integral   *)
(*     exists; the coefficient of a constant multiple of f is that multiple  *)
(*     of the coefficient of f; the coefficient depends only on the values   *)
(*     of f on the segment and is bounded by any bound for |f| on the        *)
(*     segment.                                                              *)
(*   HOROCYCLE_COEFFICIENT_FAMILY_SUMS: for f of period 1, if the            *)
(*     coefficients c_m(y) = horocycle_coefficient f m y are summable over   *)
(*     the integers (family_summable, that is, absolutely summable),         *)
(*     f(x + i y) is the sum of the family c_m(y) exp(2 pi i m x).           *)
(*   HOROCYCLE_COEFFICIENT_TRANSLATION: for f of period 1 the coefficient of *)
(*     f(z + t), t real, is exp(2 pi i m t) c_m(y).                          *)
(*                                                                           *)
(* The function y^a, for every real a, is n times continuously               *)
(* differentiable on the upper half-plane for every n                        *)
(* (CONTINUOUSLY_DIFFERENTIABLE_CX_IM_RPOW).                                 *)
(*                                                                           *)
(* General lemmas, in the first sections, not about horocycles:              *)
(*                                                                           *)
(*   - n times continuously differentiable functions: monotone in n          *)
(*     (CONTINUOUSLY_DIFFERENTIABLE_MONO), the explicit forms for            *)
(*     n = 1 and n = 2, the rule CONTINUOUSLY_DIFFERENTIABLE_HAS_DERIVATIVE  *)
(*     (a function with a derivative f' x at every point x of an open set    *)
(*     whose values f' x h are n times continuously differentiable in x is   *)
(*     n + 1 times so), and on open sets: constants, linear maps, sums,      *)
(*     differences, finite sums, bilinear and complex products, linear maps  *)
(*     after f, compositions (the chain rule), holomorphic functions and     *)
(*     holomorphic functions after f (CONTINUOUSLY_DIFFERENTIABLE_BILINEAR,  *)
(*     _COMPLEX_MUL, _LINEAR_COMPOSE, _CHAIN, _HOLOMORPHIC,                  *)
(*     _HOLOMORPHIC_COMPOSE).                                                *)
(*   - Frechet derivatives as functions of the point                         *)
(*     (FRECHET_DERIVATIVE_TRANSFORM_WITHIN_OPEN), and the derivative along  *)
(*     a line (HAS_VECTOR_DERIVATIVE_ALONG_LINE).                            *)
(*   - Integrals depending on a real parameter, with an integrable           *)
(*     majorant: continuity (CONTINUOUS_ON_INTEGRAL_PARAMETER) and           *)
(*     differentiation under the integral sign                               *)
(*     (HAS_VECTOR_DERIVATIVE_INTEGRAL), the analogue for a real parameter   *)
(*     of HAS_COMPLEX_DERIVATIVE_INTEGRAL in Multivariate/cauchy.ml,         *)
(*     with the same proof by dominated convergence.                         *)
(*   - The integral of a periodic vector function over a period does not     *)
(*     depend on the period (HAS_INTEGRAL_PERIODIC_OFFSET,                   *)
(*     HAS_INTEGRAL_PERIODIC_INTERVAL; the real case is in 100/fourier.ml),  *)
(*     and integrals of conjugates (HAS_INTEGRAL_CNJ_EQ).                    *)
(*   - Fourier series of a continuous g:real^1->complex of period 1, with    *)
(*     the coefficients c(m) = integral over [0,1] of g(x) exp(-2 pi i m x): *)
(*     orthogonality (HAS_INTEGRAL_CEXP_UNIT_PERIOD), the coefficients of a  *)
(*     translate (FOURIER_COEFFICIENT_TRANSLATION_UNIT_PERIOD), and          *)
(*     expansion: if the symmetric partial sums of the Fourier series        *)
(*     converge at a point, the limit is the value of g there                *)
(*     (FOURIER_SERIES_SYMMETRIC_SUMS_UNIT_PERIOD, _FAMILY_SUMS_).           *)
(*                                                                           *)
(* Method. The expansion comes from Fejer's theorem in the form              *)
(* FOURIER_COSINE_SERIES_UNIT_PERIOD of Multivariate/poisson_summation.ml    *)
(* (a real continuous function of period 1 is the sum of its cosine series   *)
(* at 0 if that converges), applied to                                       *)
(* u |-> Re(w g(a + u)) for w = 1 and w = -i: the cosine coefficients of     *)
(* this function are the real parts of w (c(k) e(k a) + c(-k) e(-k a)) / 2.  *)
(* ========================================================================= *)
(* Pruned for this repository: 61 of the 106 theorems of this file are kept. *)

needs "Multivariate/poisson_summation.ml";;
needs "Multivariate/family_sums.ml";;
needs "Modular/modular_group.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* General lemmas: n times continuously differentiable functions.            *)
(* ------------------------------------------------------------------------- *)

let continuously_differentiable = define
 `(continuously_differentiable 0 s (f:real^M->real^N) <=>
        f continuous_on s) /\
  (continuously_differentiable (SUC n) s f <=>
        (!x. x IN s ==> f differentiable (at x)) /\
        (!h. continuously_differentiable n s
               (\x. frechet_derivative f (at x) h)))`;;

let CONTINUOUSLY_DIFFERENTIABLE_1 = prove
 (`!f:real^M->real^N s.
        continuously_differentiable 1 s f <=>
        (!x. x IN s ==> f differentiable (at x)) /\
        (!h. (\x. frechet_derivative f (at x) h) continuous_on s)`,
  REWRITE_TAC[ONE; continuously_differentiable]);;

let CONTINUOUSLY_DIFFERENTIABLE_2 = prove
 (`!f:real^M->real^N s.
        continuously_differentiable 2 s f <=>
        (!x. x IN s ==> f differentiable (at x)) /\
        (!h x. x IN s
               ==> (\x. frechet_derivative f (at x) h) differentiable
                   (at x)) /\
        (!h h'. (\x. frechet_derivative
                       (\x. frechet_derivative f (at x) h) (at x) h')
                continuous_on s)`,
  REWRITE_TAC[TWO; ONE; continuously_differentiable] THEN MESON_TAC[]);;

let CONTINUOUSLY_DIFFERENTIABLE_1_OPEN = prove
 (`!f:real^M->real^N s.
        open s
        ==> (continuously_differentiable 1 s f <=>
             f differentiable_on s /\
             !h. (\x. frechet_derivative f (at x) h) continuous_on s)`,
  SIMP_TAC[CONTINUOUSLY_DIFFERENTIABLE_1;
           DIFFERENTIABLE_ON_EQ_DIFFERENTIABLE_AT]);;

let CONTINUOUSLY_DIFFERENTIABLE_FRECHET_DERIVATIVE = prove
 (`!n (f:real^M->real^N) s h.
        continuously_differentiable (SUC n) s f
        ==> continuously_differentiable n s
              (\x. frechet_derivative f (at x) h)`,
  SIMP_TAC[continuously_differentiable]);;

let CONTINUOUSLY_DIFFERENTIABLE_MONO = prove
 (`!f:real^M->real^N s m n.
        continuously_differentiable n s f /\ m <= n
        ==> continuously_differentiable m s f`,
  SUBGOAL_THEN
   `!n (f:real^M->real^N) s.
        continuously_differentiable (SUC n) s f
        ==> continuously_differentiable n s f`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [ASM_SMT_TAC[continuously_differentiable; CONTINUOUS_AT_IMP_CONTINUOUS_ON;
       DIFFERENTIABLE_IMP_CONTINUOUS_AT];
      ASM_SMT_TAC[continuously_differentiable]];
    GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ_ALT] THEN
    MATCH_MP_TAC TRANSITIVE_STEPWISE_LE THEN
    REPEAT(CONJ_TAC THENL [CONV_TAC TAUT; ALL_TAC]) THEN
    ASM_REWRITE_TAC[]]);;

let CONTINUOUSLY_DIFFERENTIABLE_IMP_CONTINUOUS_ON = prove
 (`!n (f:real^M->real^N) s.
        continuously_differentiable n s f ==> f continuous_on s`,
  ASM_SMT_TAC[CONTINUOUSLY_DIFFERENTIABLE_MONO; continuously_differentiable]);;

let CONTINUOUSLY_DIFFERENTIABLE_IMP_DIFFERENTIABLE_AT = prove
 (`!n (f:real^M->real^N) s x.
        continuously_differentiable n s f /\ ~(n = 0) /\ x IN s
        ==> f differentiable (at x)`,
  ASM_SMT_TAC[CONTINUOUSLY_DIFFERENTIABLE_MONO;
    CONTINUOUSLY_DIFFERENTIABLE_1]);;

let CONTINUOUSLY_DIFFERENTIABLE_EQ = prove
 (`!n (f:real^M->real^N) g s.
        open s /\ (!x. x IN s ==> f x = g x) /\
        continuously_differentiable n s f
        ==> continuously_differentiable n s g`,
  INDUCT_TAC THEN REWRITE_TAC[continuously_differentiable] THENL
   [MESON_TAC[CONTINUOUS_ON_EQ]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN s
        ==> ((g:real^M->real^N) has_derivative frechet_derivative f (at x))
            (at x)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[HAS_DERIVATIVE_TRANSFORM_WITHIN_OPEN;
      FRECHET_DERIVATIVE_WORKS];
    ALL_TAC] THEN
  ASM_SMT_TAC[differentiable; HAS_FRECHET_DERIVATIVE_UNIQUE_AT]);;

let CONTINUOUSLY_DIFFERENTIABLE_HAS_DERIVATIVE = prove
 (`!n (f:real^M->real^N) f' s.
        open s /\
        (!x. x IN s ==> (f has_derivative f' x) (at x)) /\
        (!h. continuously_differentiable n s (\x. f' x h))
        ==> continuously_differentiable (SUC n) s f`,
  ASM_SMT_TAC[continuously_differentiable; differentiable;
    CONTINUOUSLY_DIFFERENTIABLE_EQ; HAS_FRECHET_DERIVATIVE_UNIQUE_AT]);;

let CONTINUOUSLY_DIFFERENTIABLE_CONST = prove
 (`!n s c:real^N. continuously_differentiable n s (\x:real^M. c)`,
  INDUCT_TAC THEN
  ASM_REWRITE_TAC[continuously_differentiable; CONTINUOUS_ON_CONST;
                  DIFFERENTIABLE_CONST; FRECHET_DERIVATIVE_CONST_AT]);;

let CONTINUOUSLY_DIFFERENTIABLE_LINEAR = prove
 (`!n s f:real^M->real^N. linear f ==> continuously_differentiable n s f`,
  INDUCT_TAC THEN SIMP_TAC[continuously_differentiable; LINEAR_CONTINUOUS_ON;
    DIFFERENTIABLE_LINEAR] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!x. frechet_derivative (f:real^M->real^N) (at x) = f`
   (fun th -> REWRITE_TAC[th; CONTINUOUSLY_DIFFERENTIABLE_CONST]) THEN
  ASM_SMT_TAC[HAS_FRECHET_DERIVATIVE_UNIQUE_AT; HAS_DERIVATIVE_LINEAR]);;

let CONTINUOUSLY_DIFFERENTIABLE_ADD = prove
 (`!n (f:real^M->real^N) g s.
        open s /\ continuously_differentiable n s f /\
        continuously_differentiable n s g
        ==> continuously_differentiable n s (\x. f x + g x)`,
  INDUCT_TAC THENL
   [SIMP_TAC[continuously_differentiable; CONTINUOUS_ON_ADD]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_HAS_DERIVATIVE THEN
  EXISTS_TAC `\x h. frechet_derivative (f:real^M->real^N) (at x) h +
                    frechet_derivative g (at x) h` THEN
  RULE_ASSUM_TAC(REWRITE_RULE[continuously_differentiable]) THEN
  ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC HAS_DERIVATIVE_ADD THEN
  ASM_SIMP_TAC[ETA_AX; GSYM FRECHET_DERIVATIVE_WORKS]);;

let CONTINUOUSLY_DIFFERENTIABLE_LINEAR_COMPOSE = prove
 (`!n (f:real^M->real^N) (g:real^N->real^P) s.
        open s /\ linear g /\ continuously_differentiable n s f
        ==> continuously_differentiable n s (\x. g(f x))`,
  INDUCT_TAC THENL
   [ASM_SMT_TAC[continuously_differentiable; o_DEF; CONTINUOUS_ON_COMPOSE;
     LINEAR_CONTINUOUS_ON];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_HAS_DERIVATIVE THEN
  EXISTS_TAC `\x h. (g:real^N->real^P)
                    (frechet_derivative (f:real^M->real^N) (at x) h)` THEN
  ASM_SMT_TAC[continuously_differentiable; DIFF_CHAIN_AT;
    FRECHET_DERIVATIVE_WORKS; HAS_DERIVATIVE_LINEAR; o_DEF]);;

let CONTINUOUSLY_DIFFERENTIABLE_NEG = prove
 (`!n (f:real^M->real^N) s.
        open s /\ continuously_differentiable n s f
        ==> continuously_differentiable n s (\x. --f x)`,
  ASM_SMT_TAC[CONTINUOUSLY_DIFFERENTIABLE_LINEAR_COMPOSE; LINEAR_NEGATION]);;

let CONTINUOUSLY_DIFFERENTIABLE_SUB = prove
 (`!n (f:real^M->real^N) g s.
        open s /\ continuously_differentiable n s f /\
        continuously_differentiable n s g
        ==> continuously_differentiable n s (\x. f x - g x)`,
  ASM_SIMP_TAC[VECTOR_SUB; CONTINUOUSLY_DIFFERENTIABLE_ADD;
    CONTINUOUSLY_DIFFERENTIABLE_NEG]);;

let CONTINUOUSLY_DIFFERENTIABLE_VSUM = prove
 (`!n (f:A->real^M->real^N) k s.
        open s /\ FINITE k /\
        (!i. i IN k ==> continuously_differentiable n s (f i))
        ==> continuously_differentiable n s (\x. vsum k (\i. f i x))`,
  GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN
  ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[VSUM_CLAUSES; CONTINUOUSLY_DIFFERENTIABLE_CONST;
           FORALL_IN_INSERT] THEN
  ASM_SMT_TAC[CONTINUOUSLY_DIFFERENTIABLE_ADD]);;

let CONTINUOUSLY_DIFFERENTIABLE_BILINEAR = prove
 (`!n (h:real^N->real^P->real^Q) (f:real^M->real^N) g s.
        open s /\ bilinear h /\ continuously_differentiable n s f /\
        continuously_differentiable n s g
        ==> continuously_differentiable n s (\x. h (f x) (g x))`,
  INDUCT_TAC THENL
   [ASM_SMT_TAC[continuously_differentiable; BILINEAR_CONTINUOUS_ON_COMPOSE];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `continuously_differentiable n s (f:real^M->real^N) /\
    continuously_differentiable n s (g:real^M->real^P)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[CONTINUOUSLY_DIFFERENTIABLE_MONO];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[continuously_differentiable]) THEN
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN STRIP_ASSUME_TAC)) THEN
  MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_HAS_DERIVATIVE THEN
  EXISTS_TAC
   `\x d. (h:real^N->real^P->real^Q) (f x)
            (frechet_derivative (g:real^M->real^P) (at x) d) +
          h (frechet_derivative (f:real^M->real^N) (at x) d) (g x)` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_DERIVATIVE_BILINEAR_AT THEN
    ASM_SIMP_TAC[GSYM FRECHET_DERIVATIVE_WORKS];
    ALL_TAC] THEN
  X_GEN_TAC `d:real^M` THEN
  ASM_SMT_TAC[CONTINUOUSLY_DIFFERENTIABLE_ADD]);;

let CONTINUOUSLY_DIFFERENTIABLE_COMPLEX_MUL = prove
 (`!n (f:real^M->complex) g s.
        open s /\ continuously_differentiable n s f /\
        continuously_differentiable n s g
        ==> continuously_differentiable n s (\x. f x * g x)`,
  ASM_SMT_TAC[CONTINUOUSLY_DIFFERENTIABLE_BILINEAR; BILINEAR_COMPLEX_MUL]);;

let CONTINUOUSLY_DIFFERENTIABLE_COMPLEX_LMUL = prove
 (`!n (f:real^M->complex) c s.
        open s /\ continuously_differentiable n s f
        ==> continuously_differentiable n s (\x. c * f x)`,
  ASM_SMT_TAC[CONTINUOUSLY_DIFFERENTIABLE_LINEAR_COMPOSE;
    LINEAR_COMPLEX_MUL]);;

let CONTINUOUSLY_DIFFERENTIABLE_CNJ = prove
 (`!n (f:real^M->complex) s.
        open s /\ continuously_differentiable n s f
        ==> continuously_differentiable n s (\x. cnj(f x))`,
  ASM_SMT_TAC[CONTINUOUSLY_DIFFERENTIABLE_LINEAR_COMPOSE; LINEAR_CNJ]);;

let CONTINUOUS_ON_COMPOSE_GEN = prove
 (`!(f:real^M->real^N) (g:real^N->real^P) s t.
        f continuous_on s /\ g continuous_on t /\
        (!x. x IN s ==> f x IN t)
        ==> (\x. g(f x)) continuous_on s`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC LAND_CONV [GSYM o_DEF] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `t:real^N->bool` THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE]);;

let CONTINUOUSLY_DIFFERENTIABLE_CHAIN = prove
 (`!n (f:real^N->real^P) (g:real^M->real^N) s t.
        open s /\ continuously_differentiable n s g /\
        continuously_differentiable n t f /\ (!x. x IN s ==> g x IN t)
        ==> continuously_differentiable n s (\x. f(g x))`,
  INDUCT_TAC THENL
   [REWRITE_TAC[continuously_differentiable] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE_GEN THEN
    EXISTS_TAC `t:real^N->bool` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `continuously_differentiable n s (g:real^M->real^N)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[CONTINUOUSLY_DIFFERENTIABLE_MONO];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[continuously_differentiable]) THEN
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN STRIP_ASSUME_TAC)) THEN
  MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_HAS_DERIVATIVE THEN
  EXISTS_TAC
   `\x h. frechet_derivative (f:real^N->real^P) (at (g x))
            (frechet_derivative (g:real^M->real^N) (at x) h)` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[DIFF_CHAIN_AT; o_DEF; FRECHET_DERIVATIVE_WORKS];
    ALL_TAC] THEN
  X_GEN_TAC `h:real^M` THEN
  MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_EQ THEN
  EXISTS_TAC
   `\x. vsum (1..dimindex(:N))
          (\i. (frechet_derivative (g:real^M->real^N) (at x) h)$i %
               frechet_derivative (f:real^N->real^P) (at (g x))
                                  (basis i))` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `linear(frechet_derivative (f:real^N->real^P) (at (g(x:real^M))))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC LINEAR_FRECHET_DERIVATIVE THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [GSYM BASIS_EXPANSION] THEN
    ASM_SIMP_TAC[LINEAR_VSUM; FINITE_NUMSEG; o_DEF; LINEAR_CMUL];
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_VSUM THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`n:num`; `\(a:real^1) (v:real^P). drop a % v`;
    `\x. lift((frechet_derivative (g:real^M->real^N) (at x) h)$i)`;
    `\x. frechet_derivative (f:real^N->real^P) (at (g(x:real^M))) (basis i)`;
    `s:real^M->bool`] CONTINUOUSLY_DIFFERENTIABLE_BILINEAR) THEN
  REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[bilinear; linear; DROP_ADD; DROP_CMUL] THEN
    REPEAT STRIP_TAC THEN VECTOR_ARITH_TAC;
    MP_TAC(ISPECL
     [`n:num`; `\x. frechet_derivative (g:real^M->real^N) (at x) h`;
      `\v:real^N. lift(v$i)`; `s:real^M->bool`]
     CONTINUOUSLY_DIFFERENTIABLE_LINEAR_COMPOSE) THEN
    ASM_SMT_TAC[linear; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; LIFT_ADD;
      LIFT_CMUL];
    ASM_SMT_TAC[]]);;

let CONTINUOUSLY_DIFFERENTIABLE_HOLOMORPHIC = prove
 (`!n f s. open s /\ f holomorphic_on s
           ==> continuously_differentiable n s f`,
  INDUCT_TAC THENL
   [SIMP_TAC[continuously_differentiable; HOLOMORPHIC_ON_IMP_CONTINUOUS_ON];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_HAS_DERIVATIVE THEN
  EXISTS_TAC `\x h. complex_derivative f x * h` THEN
  REWRITE_TAC[GSYM has_complex_derivative;
              HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE] THEN
  ASM_SIMP_TAC[CONTINUOUSLY_DIFFERENTIABLE_COMPLEX_MUL; ETA_AX;
    CONTINUOUSLY_DIFFERENTIABLE_CONST; HOLOMORPHIC_COMPLEX_DERIVATIVE] THEN
  ASM_MESON_TAC[HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT]);;

let CONTINUOUSLY_DIFFERENTIABLE_HOLOMORPHIC_COMPOSE = prove
 (`!n (f:real^M->complex) g s t.
        open s /\ open t /\ g holomorphic_on t /\
        continuously_differentiable n s f /\ (!x. x IN s ==> f x IN t)
        ==> continuously_differentiable n s (\x. g(f x))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_CHAIN THEN
  EXISTS_TAC `t:complex->bool` THEN
  ASM_SIMP_TAC[CONTINUOUSLY_DIFFERENTIABLE_HOLOMORPHIC]);;

(* ------------------------------------------------------------------------- *)
(* General lemmas: Frechet derivatives, and derivatives along lines.         *)
(* ------------------------------------------------------------------------- *)

let FRECHET_DERIVATIVE_TRANSFORM_WITHIN_OPEN = prove
 (`!f g:real^M->real^N s x.
        open s /\ x IN s /\ (!y. y IN s ==> f y = g y)
        ==> frechet_derivative f (at x) = frechet_derivative g (at x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[frechet_derivative] THEN
  AP_TERM_TAC THEN ASM_SMT_TAC[HAS_DERIVATIVE_TRANSFORM_WITHIN_OPEN]);;

let FRECHET_DERIVATIVE_ADD = prove
 (`!f g:real^M->real^N x.
        f differentiable (at x) /\ g differentiable (at x)
        ==> frechet_derivative (\x. f x + g x) (at x) =
            \h. frechet_derivative f (at x) h + frechet_derivative g (at x) h`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_FRECHET_DERIVATIVE_UNIQUE_AT THEN
  MATCH_MP_TAC HAS_DERIVATIVE_ADD THEN
  ASM_REWRITE_TAC[GSYM FRECHET_DERIVATIVE_WORKS; ETA_AX]);;

let FRECHET_DERIVATIVE_LINEAR_COMPOSE = prove
 (`!f:real^M->real^N g:real^N->real^P x.
        f differentiable (at x) /\ linear g
        ==> frechet_derivative (\x. g(f x)) (at x) =
            \h. g(frechet_derivative f (at x) h)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_FRECHET_DERIVATIVE_UNIQUE_AT THEN
  MP_TAC(ISPECL [`f:real^M->real^N`; `g:real^N->real^P`;
                 `frechet_derivative (f:real^M->real^N) (at x)`;
                 `g:real^N->real^P`; `x:real^M`] DIFF_CHAIN_AT) THEN
  ASM_SIMP_TAC[GSYM FRECHET_DERIVATIVE_WORKS; HAS_DERIVATIVE_LINEAR] THEN
  REWRITE_TAC[o_DEF]);;

let HAS_VECTOR_DERIVATIVE_ALONG_LINE = prove
 (`!f:real^M->real^N a v t.
        f differentiable (at (a + drop t % v))
        ==> ((\t. f(a + drop t % v)) has_vector_derivative
             frechet_derivative f (at (a + drop t % v)) v) (at t)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[has_vector_derivative] THEN
  MP_TAC(ISPECL
   [`\t. (a:real^M) + drop t % v`; `f:real^M->real^N`;
    `\h. drop h % (v:real^M)`;
    `frechet_derivative (f:real^M->real^N) (at (a + drop t % v))`;
    `t:real^1`] DIFF_CHAIN_AT) THEN
  ASM_REWRITE_TAC[GSYM FRECHET_DERIVATIVE_WORKS; o_DEF] THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL
     [`\t:real^1. a:real^M`; `\h:real^1. vec 0:real^M`;
      `\t. drop t % (v:real^M)`; `\h. drop h % (v:real^M)`;
      `at(t:real^1)`] HAS_DERIVATIVE_ADD) THEN
    REWRITE_TAC[HAS_DERIVATIVE_CONST; VECTOR_ADD_LID] THEN
    DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN
    REWRITE_TAC[linear; DROP_ADD; DROP_CMUL] THEN
    CONJ_TAC THEN REPEAT GEN_TAC THEN VECTOR_ARITH_TAC;
    ASM_SMT_TAC[FUN_EQ_THM; LINEAR_CMUL; LINEAR_FRECHET_DERIVATIVE]]);;

let HAS_VECTOR_DERIVATIVE_FRECHET_DERIVATIVE_CX = prove
 (`!f:complex->complex x y.
        f differentiable (at (Cx(drop x) + ii * Cx y))
        ==> ((\x. f(Cx(drop x) + ii * Cx y)) has_vector_derivative
             frechet_derivative f (at (Cx(drop x) + ii * Cx y)) (Cx(&1)))
            (at x)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`f:complex->complex`; `ii * Cx y`; `Cx(&1)`; `x:real^1`]
    HAS_VECTOR_DERIVATIVE_ALONG_LINE) THEN
  REWRITE_TAC[COMPLEX_CMUL; COMPLEX_MUL_RID;
              ISPEC `ii * Cx y` COMPLEX_ADD_SYM]);;

let HAS_VECTOR_DERIVATIVE_FRECHET_DERIVATIVE_II = prove
 (`!f:complex->complex x y.
        f differentiable (at (Cx x + ii * Cx(drop y)))
        ==> ((\y. f(Cx x + ii * Cx(drop y))) has_vector_derivative
             frechet_derivative f (at (Cx x + ii * Cx(drop y))) ii)
            (at y)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`f:complex->complex`; `Cx x`; `ii`; `y:real^1`]
    HAS_VECTOR_DERIVATIVE_ALONG_LINE) THEN
  REWRITE_TAC[COMPLEX_CMUL; ISPECL [`Cx t`; `ii`] COMPLEX_MUL_SYM]);;

(* ------------------------------------------------------------------------- *)
(* General lemmas: integrals depending on a real parameter.                  *)
(* ------------------------------------------------------------------------- *)

let CONTINUOUS_ON_INTEGRAL_PARAMETER = prove
 (`!f:real^P->real^M->real^N s k g.
        (!x. x IN k ==> (\t. f t x) continuous_on s) /\
        (!t. t IN s ==> (f t) integrable_on k) /\
        g integrable_on k /\
        (!t x. t IN s /\ x IN k ==> norm(f t x) <= drop(g x))
        ==> (\t. integral k (f t)) continuous_on s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CONTINUOUS_ON_SEQUENTIALLY] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[o_DEF] THEN
  MP_TAC(ISPECL
   [`\n:num. (f:real^P->real^M->real^N) (x n)`;
    `(f:real^P->real^M->real^N) a`;
    `g:real^M->real^1`; `k:real^M->bool`] DOMINATED_CONVERGENCE) THEN
  ASM_SMT_TAC[CONTINUOUS_ON_SEQUENTIALLY; o_DEF]);;

let HAS_VECTOR_DERIVATIVE_INTEGRAL = prove
 (`!f:real^1->real^M->real^N f' s k g t.
        open s /\
        (!u x. u IN s /\ x IN k
               ==> ((\u. f u x) has_vector_derivative f' u x) (at u)) /\
        (!u. u IN s ==> (f u) integrable_on k) /\
        g integrable_on k /\
        (!u x. u IN s /\ x IN k ==> norm(f' u x) <= drop(g x)) /\
        t IN s
        ==> (f' t) integrable_on k /\
            ((\u. integral k (f u)) has_vector_derivative
             integral k (f' t)) (at t)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "der") STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(MP_TAC o SPEC `t:real^1` o
    GEN_REWRITE_RULE I [OPEN_CONTAINS_BALL]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!x u. x IN k /\ u IN ball(t,e)
          ==> norm((f:real^1->real^M->real^N) u x - f t x)
              <= drop(g x) * norm(u - t)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`\u. (f:real^1->real^M->real^N) u x`;
      `\u h. drop h % (f':real^1->real^M->real^N) u x`;
      `ball(t:real^1,e)`; `drop((g:real^M->real^1) x)`]
     DIFFERENTIABLE_BOUND) THEN
    REWRITE_TAC[CONVEX_BALL] THEN ANTS_TAC THENL
     [CONJ_TAC THEN X_GEN_TAC `v:real^1` THEN DISCH_TAC THENL
       [ASM_SMT_TAC[HAS_DERIVATIVE_AT_WITHIN; has_vector_derivative];
        W(MP_TAC o PART_MATCH (lhand o rand) ONORM_LE_EQ o snd) THEN
        ANTS_TAC THENL
         [REWRITE_TAC[linear; DROP_ADD; DROP_CMUL] THEN
          CONJ_TAC THEN REPEAT GEN_TAC THEN VECTOR_ARITH_TAC;
          DISCH_THEN SUBST1_TAC] THEN
        ASM_SMT_TAC[NORM_MUL; NORM_1; REAL_LE_RMUL]];
      ASM_SIMP_TAC[CENTRE_IN_BALL]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:num->real^1.
        (!n. x n IN ball(t,e) DELETE t) /\ (x --> t) sequentially
        ==> (f' t:real^M->real^N) integrable_on k /\
            ((\n. inv(drop(x n - t)) %
                  (integral k (f(x n)) - integral k (f t))) -->
             integral k (f' t)) sequentially`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:num->real^1` THEN REWRITE_TAC[IN_DELETE] THEN STRIP_TAC THEN
    SUBGOAL_THEN `!n. (x:num->real^1) n IN s` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\n y. inv(drop((x:num->real^1) n - t)) %
             ((f:real^1->real^M->real^N) (x n) y - f t y)`;
      `(f':real^1->real^M->real^N) t`;
      `g:real^M->real^1`; `k:real^M->bool`] DOMINATED_CONVERGENCE) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[INTEGRABLE_CMUL; INTEGRABLE_SUB; ETA_AX];
        ASM_REWRITE_TAC[];
        ASM_SMT_TAC[NORM_MUL; REAL_ABS_INV; real_div; NORM_1;
          NORM_POS_LT; VECTOR_SUB_EQ; REAL_LE_LDIV_EQ];
        ASM_SMT_TAC[HAS_VECTOR_DERIVATIVE_AT_1D; LIM_AT_SEQUENTIALLY; o_DEF]];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    ASM_SMT_TAC[INTEGRABLE_SUB; INTEGRAL_CMUL;
      INTEGRAL_SUB];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[LIMPT_SEQUENTIAL; LIMPT_BALL; CENTRE_IN_CBALL];
    REWRITE_TAC[HAS_VECTOR_DERIVATIVE_AT_1D] THEN
    ASM_SMT_TAC[LIM_WITHIN_OPEN; OPEN_BALL; CENTRE_IN_BALL;
      LIM_WITHIN_SEQUENTIALLY; o_DEF]]);;

(* ------------------------------------------------------------------------- *)
(* General lemmas: integrals of periodic functions over a period, and        *)
(* integrals of conjugates.                                                  *)
(* ------------------------------------------------------------------------- *)

let HAS_INTEGRAL_PERIODIC_OFFSET = prove
 (`!f:real^1->real^N i a b c.
        (!x. f(x + (b - a)) = f x) /\ (f has_integral i) (interval[a,b])
        ==> ((\x. f(x + c)) has_integral i) (interval[a,b])`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ONCE_REWRITE_TAC[HAS_INTEGRAL_COMPONENTWISE] THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `j:num` THEN
  DISCH_THEN(fun th -> STRIP_TAC THEN MP_TAC th) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`\t. (f:real^1->real^N)(lift t)$j`; `(i:real^N)$j`;
    `drop a`; `drop b`; `drop c`] HAS_REAL_INTEGRAL_PERIODIC_OFFSET) THEN
  ASM_REWRITE_TAC[has_real_integral; o_DEF; IMAGE_LIFT_REAL_INTERVAL; LIFT_ADD;
    LIFT_SUB; LIFT_DROP]);;

let INTEGRAL_PERIODIC_OFFSET = prove
 (`!f:real^1->real^N a b c.
        (!x. f(x + (b - a)) = f x) /\ f integrable_on interval[a,b]
        ==> integral (interval[a,b]) (\x. f(x + c)) =
            integral (interval[a,b]) f`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC INTEGRAL_UNIQUE THEN
  MATCH_MP_TAC HAS_INTEGRAL_PERIODIC_OFFSET THEN
  ASM_REWRITE_TAC[GSYM HAS_INTEGRAL_INTEGRAL]);;

let HAS_INTEGRAL_PERIODIC_INTERVAL = prove
 (`!f:real^1->real^N i a b c.
        (!x. f(x + (b - a)) = f x) /\ (f has_integral i) (interval[a,b])
        ==> (f has_integral i) (interval[a + c,b + c])`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o SPEC `c:real^1` o
    MATCH_MP HAS_INTEGRAL_PERIODIC_OFFSET) THEN
  ONCE_REWRITE_TAC[VECTOR_ADD_SYM] THEN
  REWRITE_TAC[HAS_INTEGRAL_TRANSLATION; GSYM INTERVAL_TRANSLATION]);;

let HAS_INTEGRAL_CNJ_EQ = prove
 (`!f:real^N->complex i s.
        ((\x. cnj(f x)) has_integral cnj i) s <=> (f has_integral i) s`,
  REPEAT GEN_TAC THEN EQ_TAC THEN
  DISCH_THEN(MP_TAC o ISPEC `cnj` o
    MATCH_MP (REWRITE_RULE[IMP_CONJ] HAS_INTEGRAL_LINEAR)) THEN
  REWRITE_TAC[LINEAR_CNJ; o_DEF; CNJ_CNJ; ETA_AX]);;

(* ------------------------------------------------------------------------- *)
(* General lemmas: the functions exp(2 pi i m x) on the unit interval.       *)
(* ------------------------------------------------------------------------- *)

let CEXP_2PI_II_INT = prove
 (`!n. cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int n)) = Cx(&1)`,
  GEN_TAC THEN MP_TAC(SPEC `real_of_int n` CEXP_INTEGER_2PI) THEN
  REWRITE_TAC[INTEGER_REAL_OF_INT; CX_MUL] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
  CONV_TAC COMPLEX_RING);;

let CEXP_2PI_II_INT_PERIODIC = prove
 (`!m x. cexp(--(Cx(&2) * Cx pi * ii * Cx(real_of_int m) *
                 Cx(drop(x + vec 1)))) =
         cexp(--(Cx(&2) * Cx pi * ii * Cx(real_of_int m) * Cx(drop x)))`,
  ASM_SMT_TAC[CEXP_2PI_II_INT; DROP_ADD; DROP_VEC; CX_ADD;
    COMPLEX_ADD_LDISTRIB; CEXP_ADD; COMPLEX_MUL_RID; CEXP_NEG]);;

let NORM_CEXP_2PI_II_INT = prove
 (`!m x. norm(cexp(--(Cx(&2) * Cx pi * ii * Cx(real_of_int m) * Cx x))) =
         &1`,
  REWRITE_TAC[NORM_CEXP; RE_NEG; GSYM CX_MUL; RE_MUL_CX; RE_MUL_II; IM_CX;
              REAL_MUL_RZERO; REAL_NEG_0; REAL_EXP_0]);;

let CONTINUOUS_ON_CEXP_CX_DROP = prove
 (`!c s. (\x:real^1. cexp(c * Cx(drop x))) continuous_on s`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [GSYM o_DEF] THEN
  ASM_SMT_TAC[CONTINUOUS_ON_COMPOSE; CONTINUOUS_ON_CEXP;
    CONTINUOUS_ON_COMPLEX_LMUL; CONTINUOUS_ON_CX_DROP; CONTINUOUS_ON_ID]);;

let CONTINUOUS_ON_CEXP_2PI_II_INT = prove
 (`!m s. (\x. cexp(--(Cx(&2) * Cx pi * ii * Cx(real_of_int m) *
                      Cx(drop x)))) continuous_on s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[COMPLEX_RING `--(a * b * c * d * e):complex = (--(a * b * c * d))
    * e`; CONTINUOUS_ON_CEXP_CX_DROP]);;

let HAS_INTEGRAL_CEXP_UNIT_PERIOD = prove
 (`!n. ((\x. cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int n) * Cx(drop x)))
        has_integral (if n = &0 then Cx(&1) else Cx(&0)))
       (interval[vec 0,vec 1])`,
  GEN_TAC THEN COND_CASES_TAC THENL
   [ASM_REWRITE_TAC[int_of_num_th; COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO;
                    CEXP_0] THEN
    ASM_SMT_TAC[HAS_INTEGRAL_CONST; CONTENT_UNIT_1; VECTOR_MUL_LID];
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_RING
   `a * b * c * d * e:complex = (a * b * c * d) * e`] THEN
  SUBGOAL_THEN
   `~(Cx(&2) * Cx pi * ii * Cx(real_of_int n) = Cx(&0)) /\
    cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int n)) = Cx(&1)`
  MP_TAC THENL
   [ASM_SMT_TAC[CEXP_2PI_II_INT; COMPLEX_ENTIRE; CX_INJ; II_NZ; PI_NZ];
    ALL_TAC] THEN
  SPEC_TAC(`Cx(&2) * Cx pi * ii * Cx(real_of_int n)`,`c:complex`) THEN
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\x:real^1. cexp(c * Cx(drop x)) / c`;
    `\x:real^1. cexp(c * Cx(drop x))`;
    `vec 0:real^1`; `vec 1:real^1`] FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
  ASM_REWRITE_TAC[DROP_VEC; REAL_POS; COMPLEX_MUL_RZERO; COMPLEX_MUL_RID;
                  CEXP_0; COMPLEX_SUB_REFL] THEN
  DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `x:real^1` THEN DISCH_TAC THEN
  MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_AT_WITHIN THEN
  MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_REAL_COMPLEX THEN
  COMPLEX_DIFF_TAC THEN
  UNDISCH_TAC `~(c = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* General lemmas: Fourier coefficients and Fourier series of continuous     *)
(* complex functions of period 1.                                            *)
(* ------------------------------------------------------------------------- *)

let FOURIER_INTEGRAND_UNIT_PERIOD = prove
 (`!g:real^1->complex m i c.
        (!x. g(x + vec 1) = g x) /\
        ((\x. g x * cexp(--(Cx(&2) * Cx pi * ii * Cx(real_of_int m) *
                            Cx(drop x))))
         has_integral i) (interval[vec 0,vec 1])
        ==> ((\x. g x * cexp(--(Cx(&2) * Cx pi * ii * Cx(real_of_int m) *
                                Cx(drop x))))
             has_integral i) (interval[c,vec 1 + c])`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\x. (g:real^1->complex) x *
         cexp(--(Cx(&2) * Cx pi * ii * Cx(real_of_int m) * Cx(drop x)))`;
    `i:complex`; `vec 0:real^1`; `vec 1:real^1`; `c:real^1`]
   HAS_INTEGRAL_PERIODIC_INTERVAL) THEN
  ASM_REWRITE_TAC[VECTOR_SUB_RZERO; VECTOR_ADD_LID;
                  CEXP_2PI_II_INT_PERIODIC]);;

let FOURIER_COEFFICIENT_TRANSLATION_UNIT_PERIOD = prove
 (`!g:real^1->complex a m.
        g continuous_on (:real^1) /\ (!x. g(x + vec 1) = g x)
        ==> integral (interval[vec 0,vec 1])
              (\x. g(x + a) *
                   cexp(--(Cx(&2) * Cx pi * ii * Cx(real_of_int m) *
                           Cx(drop x)))) =
            cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int m) * Cx(drop a)) *
            integral (interval[vec 0,vec 1])
              (\x. g x *
                   cexp(--(Cx(&2) * Cx pi * ii * Cx(real_of_int m) *
                           Cx(drop x))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `m:int` CEXP_2PI_II_INT) THEN
  REWRITE_TAC[COMPLEX_RING
   `a * b * c * d * e:complex = (a * b * c * d) * e`] THEN
  SPEC_TAC(`Cx(&2) * Cx pi * ii * Cx(real_of_int m)`,`c:complex`) THEN
  GEN_TAC THEN DISCH_TAC THEN
  ABBREV_TAC
   `f = \x. (g:real^1->complex) x * cexp(--(c * Cx(drop x)))` THEN
  SUBGOAL_THEN
   `(f:real^1->complex) continuous_on (:real^1) /\
    (!x. f(x + (vec 1 - vec 0)) = f x)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "f" THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN
      ASM_REWRITE_TAC[GSYM COMPLEX_MUL_LNEG; CONTINUOUS_ON_CEXP_CX_DROP];
      ASM_REWRITE_TAC[VECTOR_SUB_RZERO; DROP_ADD; DROP_VEC; CX_ADD;
        COMPLEX_ADD_LDISTRIB; CEXP_ADD; COMPLEX_MUL_RID;
        CEXP_NEG]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x. (g:real^1->complex)(x + a) * cexp(--(c * Cx(drop x)))) =
    (\x. cexp(c * Cx(drop a)) * f(x + a))`
  SUBST1_TAC THENL
   [EXPAND_TAC "f" THEN REWRITE_TAC[FUN_EQ_THM; DROP_ADD; CX_ADD;
      COMPLEX_ADD_LDISTRIB; COMPLEX_NEG_ADD; CEXP_ADD] THEN
    X_GEN_TAC `x:real^1` THEN
    MATCH_MP_TAC(COMPLEX_FIELD
     `u * v = Cx(&1) ==> gx * ex = u * gx * ex * v`) THEN
    REWRITE_TAC[GSYM CEXP_ADD; COMPLEX_ADD_RINV; CEXP_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x. (f:real^1->complex)(x + a)) integrable_on interval[vec 0,vec 1]`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE_GEN THEN EXISTS_TAC `(:real^1)` THEN
    ASM_SIMP_TAC[CONTINUOUS_ON_ADD; CONTINUOUS_ON_ID; CONTINUOUS_ON_CONST;
                 IN_UNIV];
    ALL_TAC] THEN
  ASM_SMT_TAC[INTEGRAL_COMPLEX_LMUL; INTEGRAL_PERIODIC_OFFSET;
    INTEGRABLE_CONTINUOUS; CONTINUOUS_ON_SUBSET]);;

let FOURIER_SERIES_SYMMETRIC_SUMS_UNIT_PERIOD_LEMMA1 = prove
 (`!g:real^1->complex w k.
      g continuous_on (:real^1) /\ (!x. g(x + vec 1) = g x)
      ==> ((\u. Re(w * g(lift u)) * cos(&2 * pi * &k * u))
           has_real_integral
           Re(w * (integral (interval[vec 0,vec 1])
                     (\x. g x * cexp(--(Cx(&2) * Cx pi * ii *
                                        Cx(real_of_int(&k)) * Cx(drop x)))) +
                   integral (interval[vec 0,vec 1])
                     (\x. g x * cexp(--(Cx(&2) * Cx pi * ii *
                                        Cx(real_of_int(-- &k)) *
                                        Cx(drop x)))))) / &2)
          (real_interval[--(&1 / &2),&1 / &2])`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!m. ((\x. (g:real^1->complex) x *
              cexp(--(Cx(&2) * Cx pi * ii * Cx(real_of_int m) * Cx(drop x))))
         has_integral
         integral (interval[vec 0,vec 1])
           (\x. g x * cexp(--(Cx(&2) * Cx pi * ii * Cx(real_of_int m) *
                              Cx(drop x)))))
        (interval[lift(--(&1 / &2)),lift(&1 / &2)])`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    SUBGOAL_THEN `lift(&1 / &2) = vec 1 + lift(--(&1 / &2))` SUBST1_TAC THENL
     [ASM_SMT_TAC[LIFT_NUM; LIFT_ADD];
      ALL_TAC] THEN
    MATCH_MP_TAC FOURIER_INTEGRAND_UNIT_PERIOD THEN
    ASM_SMT_TAC[HAS_INTEGRAL_INTEGRAL; INTEGRABLE_CONTINUOUS;
      CONTINUOUS_ON_COMPLEX_MUL; CONTINUOUS_ON_CEXP_2PI_II_INT;
      CONTINUOUS_ON_SUBSET; SUBSET_UNIV];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> MP_TAC(MATCH_MP HAS_INTEGRAL_ADD
    (CONJ (SPEC `&k:int` th) (SPEC `-- &k:int` th)))) THEN
  DISCH_THEN(MP_TAC o SPEC `w:complex` o
    MATCH_MP HAS_INTEGRAL_COMPLEX_LMUL) THEN
  REWRITE_TAC[GSYM IMAGE_LIFT_REAL_INTERVAL] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o MATCH_MP HAS_REAL_INTEGRAL_RE_IM) THEN
  DISCH_THEN(MP_TAC o SPEC `inv(&2)` o MATCH_MP HAS_REAL_INTEGRAL_RMUL) THEN
  REWRITE_TAC[GSYM real_div; LIFT_DROP] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ABS_TAC THEN
  REWRITE_TAC[COMPLEX_RING
   `w * (g * a + g * b):complex = (w * g) * (a + b)`] THEN
  SUBGOAL_THEN
   `cexp(--(Cx(&2) * Cx pi * ii * Cx(real_of_int(&k)) * Cx x)) +
    cexp(--(Cx(&2) * Cx pi * ii * Cx(real_of_int(-- &k)) * Cx x)) =
    Cx(&2 * cos(&2 * pi * &k * x))`
  SUBST1_TAC THENL
   [REWRITE_TAC[int_neg_th; int_of_num_th; CX_NEG; CX_MUL; CX_COS; ccos] THEN
    SUBGOAL_THEN
     `--(Cx(&2) * Cx pi * ii * Cx(&k) * Cx x) =
      --ii * (Cx(&2) * Cx pi * Cx(&k) * Cx x) /\
      --(Cx(&2) * Cx pi * ii * --Cx(&k) * Cx x) =
      ii * (Cx(&2) * Cx pi * Cx(&k) * Cx x)`
     (fun th -> REWRITE_TAC[th])
    THENL [CONJ_TAC THEN CONV_TAC COMPLEX_RING; CONV_TAC COMPLEX_FIELD];
    REWRITE_TAC[RE_MUL_CX] THEN REAL_ARITH_TAC]);;

let FOURIER_SERIES_SYMMETRIC_SUMS_UNIT_PERIOD_LEMMA2 = prove
 (`!g:real^1->complex l.
      g continuous_on (:real^1) /\ (!x. g(x + vec 1) = g x) /\
      ((\m. integral (interval[vec 0,vec 1])
              (\x. g x * cexp(--(Cx(&2) * Cx pi * ii *
                                 Cx(real_of_int m) * Cx(drop x)))))
       symmetric_sums l) (:int)
      ==> g(vec 0) = l`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!w. Re(w * (g:real^1->complex)(vec 0)) = Re(w * l)`
  ASSUME_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[COMPLEX_EQ; COMPLEX_MUL_LID; RE_MUL_II]] THEN
  X_GEN_TAC `w:complex` THEN
  FIRST_X_ASSUM(MP_TAC o
    GEN_REWRITE_RULE I [SYMMETRIC_SUMS_SERIES_ALT]) THEN
  DISCH_THEN(MP_TAC o SPEC `w:complex` o MATCH_MP SERIES_COMPLEX_LMUL) THEN
  DISCH_THEN(MP_TAC o MATCH_MP REAL_SUMS_RE) THEN
  DISCH_THEN(MP_TAC o SPEC `inv(&2)` o MATCH_MP REAL_SERIES_RMUL) THEN
  REWRITE_TAC[o_DEF; GSYM real_div] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(!k. real_integral (real_interval[--(&1 / &2),&1 / &2])
           (\u. Re(w * (g:real^1->complex)(lift u)) *
                cos(&2 * pi * &k * u)) =
         Re(w * (integral (interval[vec 0,vec 1])
                   (\x. g x * cexp(--(Cx(&2) * Cx pi * ii *
                                      Cx(real_of_int(&k)) *
                                      Cx(drop x)))) +
                 integral (interval[vec 0,vec 1])
                   (\x. g x * cexp(--(Cx(&2) * Cx pi * ii *
                                      Cx(real_of_int(-- &k)) *
                                      Cx(drop x)))))) / &2) /\
    real_integral (real_interval[--(&1 / &2),&1 / &2])
           (\u. Re(w * (g:real^1->complex)(lift u))) =
    Re(w * integral (interval[vec 0,vec 1])
                   (\x. g x * cexp(--(Cx(&2) * Cx pi * ii *
                                      Cx(real_of_int(&0)) *
                                      Cx(drop x)))))`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN
      MATCH_MP_TAC FOURIER_SERIES_SYMMETRIC_SUMS_UNIT_PERIOD_LEMMA1 THEN
        ASM_REWRITE_TAC[];
      DISCH_THEN(MP_TAC o SPEC `0`) THEN
      REWRITE_TAC[REAL_MUL_LZERO; REAL_MUL_RZERO; COS_0; REAL_MUL_RID;
                  INT_NEG_0] THEN
      ASM_SMT_TAC[COMPLEX_ADD_LDISTRIB; RE_ADD]];
    ALL_TAC] THEN
  MP_TAC(ISPEC `\u. Re(w * (g:real^1->complex)(lift u))`
    FOURIER_COSINE_SERIES_UNIT_PERIOD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC
   `Re(w * (l - integral (interval[vec 0,vec 1])
                   (\x. (g:real^1->complex) x *
                        cexp(--(Cx(&2) * Cx pi * ii *
                                Cx(real_of_int(&0)) * Cx(drop x)))))) /
    &2`) THEN
  ASM_REWRITE_TAC[LIFT_ADD; LIFT_NUM] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_CONTINUOUS_ON; o_DEF; IMAGE_LIFT_UNIV; LIFT_DROP; RE_DEF;
      CONTINUOUS_ON_LIFT_COMPONENT_COMPOSE; CONTINUOUS_ON_COMPLEX_LMUL];
    ASM_SMT_TAC[COMPLEX_SUB_LDISTRIB; RE_SUB]]);;

let FOURIER_SERIES_SYMMETRIC_SUMS_UNIT_PERIOD = prove
 (`!g:real^1->complex l a.
        g continuous_on (:real^1) /\ (!x. g(x + vec 1) = g x) /\
        ((\m. integral (interval[vec 0,vec 1])
                (\x. g x * cexp(--(Cx(&2) * Cx pi * ii *
                                   Cx(real_of_int m) * Cx(drop x)))) *
              cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int m) * Cx(drop a)))
         symmetric_sums l) (:int)
        ==> g a = l`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\x. (g:real^1->complex)(x + a)`; `l:complex`]
         FOURIER_SERIES_SYMMETRIC_SUMS_UNIT_PERIOD_LEMMA2) THEN
  REWRITE_TAC[VECTOR_ADD_LID] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_COMPOSE_GEN THEN EXISTS_TAC `(:real^1)` THEN
    ASM_SIMP_TAC[CONTINUOUS_ON_ADD; CONTINUOUS_ON_ID; CONTINUOUS_ON_CONST;
                 IN_UNIV];
    GEN_TAC THEN
    ONCE_REWRITE_TAC[VECTOR_ARITH `(x + v) + a:real^1 = (x + a) + v`] THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(MP_TAC o check (is_comb o concl)) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    ASM_SMT_TAC[FOURIER_COEFFICIENT_TRANSLATION_UNIT_PERIOD;
      COMPLEX_MUL_SYM]]);;

let FOURIER_SERIES_FAMILY_SUMS_UNIT_PERIOD = prove
 (`!g:real^1->complex a.
        g continuous_on (:real^1) /\ (!x. g(x + vec 1) = g x) /\
        family_summable (:int)
          (\m. integral (interval[vec 0,vec 1])
                (\x. g x * cexp(--(Cx(&2) * Cx pi * ii *
                                   Cx(real_of_int m) * Cx(drop x)))))
        ==> ((\m. integral (interval[vec 0,vec 1])
                   (\x. g x * cexp(--(Cx(&2) * Cx pi * ii *
                                      Cx(real_of_int m) * Cx(drop x)))) *
                  cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int m) *
                       Cx(drop a)))
             family_sums g a) (:int)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `family_summable (:int)
     (\m. integral (interval[vec 0,vec 1])
           (\x. (g:real^1->complex) x *
                cexp(--(Cx(&2) * Cx pi * ii *
                        Cx(real_of_int m) * Cx(drop x)))) *
          cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int m) * Cx(drop a)))`
  MP_TAC THENL
   [ONCE_REWRITE_TAC[GSYM FAMILY_SUMMABLE_NORM] THEN
    FIRST_X_ASSUM(MP_TAC o
      GEN_REWRITE_RULE I [GSYM FAMILY_SUMMABLE_NORM]) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN ABS_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; NORM_CEXP; RE_MUL_CX; RE_MUL_II; IM_CX;
                REAL_MUL_RZERO; REAL_NEG_0; REAL_EXP_0;
                REAL_MUL_RID; GSYM CX_MUL];
    REWRITE_TAC[family_summable] THEN
    ASM_SMT_TAC[FOURIER_SERIES_SYMMETRIC_SUMS_UNIT_PERIOD;
      FAMILY_SUMS_IMP_SYMMETRIC_SUMS]]);;

(* ------------------------------------------------------------------------- *)
(* The hyperbolic Laplacian of weight k.                                     *)
(* ------------------------------------------------------------------------- *)

let hyperbolic_laplacian = new_definition
 `hyperbolic_laplacian (k:real) (f:complex->complex) (z:complex) =
        --Cx(Im z pow 2) *
        (frechet_derivative
           (\w. frechet_derivative f (at w) (Cx(&1))) (at z) (Cx(&1)) +
         frechet_derivative
           (\w. frechet_derivative f (at w) ii) (at z) ii) +
        ii * Cx(k * Im z) * frechet_derivative f (at z) (Cx(&1))`;;

(* ------------------------------------------------------------------------- *)
(* The powers y^a are n times continuously differentiable.                   *)
(* ------------------------------------------------------------------------- *)

let CONTINUOUSLY_DIFFERENTIABLE_CX_IM_RPOW = prove
 (`!n a. continuously_differentiable n upper_halfplane
           (\z. Cx(Im z rpow a))`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_EQ THEN
  EXISTS_TAC `\z. Cx(Im z) cpow Cx a` THEN
  SIMP_TAC[OPEN_UPPER_HALFPLANE; IN_UPPER_HALFPLANE; CX_RPOW] THEN
  MP_TAC(ISPECL
   [`n:num`; `\z. Cx(Im z)`; `\u. u cpow Cx a`; `upper_halfplane`;
    `{u | Re u > &0}`] CONTINUOUSLY_DIFFERENTIABLE_HOLOMORPHIC_COMPOSE) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[OPEN_UPPER_HALFPLANE; OPEN_HALFSPACE_RE_GT; IN_ELIM_THM;
              RE_CX; real_gt; IN_UPPER_HALFPLANE] THEN
  CONJ_TAC THENL
   [SIMP_TAC[HOLOMORPHIC_ON_OPEN; REWRITE_RULE[real_gt] OPEN_HALFSPACE_RE_GT;
             IN_ELIM_THM] THEN
    ASM_SMT_TAC[HAS_COMPLEX_DERIVATIVE_CPOW];
    ASM_SMT_TAC[CONTINUOUSLY_DIFFERENTIABLE_LINEAR; LINEAR_CX_IM; o_DEF]]);;

(* ------------------------------------------------------------------------- *)
(* Fourier coefficients on horocycles: existence, scalar multiples and       *)
(* bounds.                                                                   *)
(* ------------------------------------------------------------------------- *)

let horocycle_coefficient = new_definition
 `!f m y. horocycle_coefficient (f:complex->complex) (m:int) (y:real) =
        integral (interval[vec 0,vec 1])
          (\x. f(Cx(drop x) + ii * Cx y) *
               cexp(--(Cx(&2) * Cx pi * ii * Cx(real_of_int m) *
                       Cx(drop x))))`;;

let CONTINUOUS_ON_HOROCYCLE = prove
 (`!f:complex->complex y s.
        f continuous_on upper_halfplane /\ &0 < y
        ==> (\x. f(Cx(drop x) + ii * Cx y)) continuous_on s`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_ON_COMPOSE_GEN THEN
  EXISTS_TAC `upper_halfplane` THEN
  ASM_SIMP_TAC[CONTINUOUS_ON_ADD; CONTINUOUS_ON_CX_DROP; CONTINUOUS_ON_ID;
    CONTINUOUS_ON_CONST; IN_UPPER_HALFPLANE; IM_ADD; IM_CX; IM_MUL_II;
    RE_CX; REAL_ADD_LID]);;

let CONTINUOUS_ON_VERTICAL_LINE = prove
 (`!f:complex->complex x s.
        f continuous_on upper_halfplane /\ (!t. t IN s ==> &0 < drop t)
        ==> (\t. f(Cx x + ii * Cx(drop t))) continuous_on s`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_ON_COMPOSE_GEN THEN
  EXISTS_TAC `upper_halfplane` THEN
  ASM_SIMP_TAC[CONTINUOUS_ON_ADD; CONTINUOUS_ON_COMPLEX_LMUL;
    CONTINUOUS_ON_CX_DROP; CONTINUOUS_ON_ID; CONTINUOUS_ON_CONST;
    IN_UPPER_HALFPLANE; IM_ADD; IM_CX; IM_MUL_II; RE_CX; REAL_ADD_LID]);;

let HOROCYCLE_PERIODIC = prove
 (`!f:complex->complex y.
        (!z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z) /\ &0 < y
        ==> !x. f(Cx(drop(x + vec 1)) + ii * Cx y) =
                f(Cx(drop x) + ii * Cx y)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[DROP_ADD; DROP_VEC; CX_ADD] THEN
  ONCE_REWRITE_TAC[COMPLEX_RING `(a + b) + c:complex = (a + c) + b`] THEN
  ASM_SMT_TAC[IN_UPPER_HALFPLANE; IM_ADD; IM_CX; IM_MUL_II; RE_CX]);;

let HAS_INTEGRAL_HOROCYCLE_COEFFICIENT = prove
 (`!f m y.
        f continuous_on upper_halfplane /\ &0 < y
        ==> ((\x. f(Cx(drop x) + ii * Cx y) *
                  cexp(--(Cx(&2) * Cx pi * ii * Cx(real_of_int m) *
                          Cx(drop x))))
             has_integral horocycle_coefficient f m y)
            (interval[vec 0,vec 1])`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[horocycle_coefficient; GSYM HAS_INTEGRAL_INTEGRAL;
    INTEGRABLE_CONTINUOUS; CONTINUOUS_ON_COMPLEX_MUL; CONTINUOUS_ON_HOROCYCLE;
    CONTINUOUS_ON_CEXP_2PI_II_INT]);;

let HOROCYCLE_COEFFICIENT_EQ = prove
 (`!f g m y.
        (!x. &0 <= x /\ x <= &1
             ==> f(Cx x + ii * Cx y) = g(Cx x + ii * Cx y))
        ==> horocycle_coefficient f m y = horocycle_coefficient g m y`,
  ASM_SMT_TAC[horocycle_coefficient; INTEGRAL_EQ; IN_INTERVAL_1; DROP_VEC]);;

let HOROCYCLE_COEFFICIENT_LMUL = prove
 (`!f c m y.
        f continuous_on upper_halfplane /\ &0 < y
        ==> horocycle_coefficient (\z. c * f z) m y =
            c * horocycle_coefficient f m y`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC LAND_CONV [horocycle_coefficient] THEN
  REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN MATCH_MP_TAC INTEGRAL_UNIQUE THEN
  MATCH_MP_TAC HAS_INTEGRAL_COMPLEX_LMUL THEN
  ASM_SIMP_TAC[HAS_INTEGRAL_HOROCYCLE_COEFFICIENT]);;

let HOROCYCLE_COEFFICIENT_BOUND = prove
 (`!f m y B.
        f continuous_on upper_halfplane /\ &0 < y /\
        (!x. &0 <= x /\ x <= &1 ==> norm(f(Cx x + ii * Cx y)) <= B)
        ==> norm(horocycle_coefficient f m y) <= B`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\x. (f:complex->complex)(Cx(drop x) + ii * Cx y) *
         cexp(--(Cx(&2) * Cx pi * ii * Cx(real_of_int m) * Cx(drop x)))`;
    `vec 0:real^1`; `vec 1:real^1`; `horocycle_coefficient f m y`;
    `B:real`] HAS_INTEGRAL_BOUND) THEN
  ASM_SIMP_TAC[HAS_INTEGRAL_HOROCYCLE_COEFFICIENT; CONTENT_UNIT_1;
               REAL_MUL_RID] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[COMPLEX_NORM_MUL; NORM_CEXP_2PI_II_INT; REAL_MUL_RID;
    IN_INTERVAL_1; DROP_VEC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `&0`) THEN
  REWRITE_TAC[REAL_POS] THEN CONV_TAC NORM_ARITH);;

(* ------------------------------------------------------------------------- *)
(* Expansion.                                                                *)
(* ------------------------------------------------------------------------- *)

let HOROCYCLE_COEFFICIENT_FAMILY_SUMS = prove
 (`!f y x.
        f continuous_on upper_halfplane /\
        (!z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z) /\ &0 < y /\
        family_summable (:int) (\m. horocycle_coefficient f m y)
        ==> ((\m. horocycle_coefficient f m y *
                  cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int m) * Cx x))
             family_sums f(Cx x + ii * Cx y)) (:int)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\x. (f:complex->complex)(Cx(drop x) + ii * Cx y)`;
                 `lift x`]
    FOURIER_SERIES_FAMILY_SUMS_UNIT_PERIOD) THEN
  REWRITE_TAC[LIFT_DROP; GSYM horocycle_coefficient] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[CONTINUOUS_ON_HOROCYCLE; HOROCYCLE_PERIODIC]);;

(* ------------------------------------------------------------------------- *)
(* Translations.                                                             *)
(* ------------------------------------------------------------------------- *)

let HOROCYCLE_COEFFICIENT_TRANSLATION = prove
 (`!f t m y.
        f continuous_on upper_halfplane /\
        (!z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z) /\ &0 < y
        ==> horocycle_coefficient (\z. f(z + Cx t)) m y =
            cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int m) * Cx t) *
            horocycle_coefficient f m y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\x. (f:complex->complex)(Cx(drop x) + ii * Cx y)`;
                 `lift t`; `m:int`]
    FOURIER_COEFFICIENT_TRANSLATION_UNIT_PERIOD) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[CONTINUOUS_ON_HOROCYCLE; HOROCYCLE_PERIODIC];
    ALL_TAC] THEN
  REWRITE_TAC[horocycle_coefficient; LIFT_DROP; DROP_ADD; CX_ADD] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN ABS_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  CONV_TAC COMPLEX_RING);;
