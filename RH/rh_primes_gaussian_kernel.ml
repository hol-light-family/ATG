(* ========================================================================= *)
(* Gaussian kernels: the density of variance v, the contour kernel           *)
(*   rh_primes_gaussian_kernel v t z = exp((z - 1) t + (v / 2) (z - 1)^2),   *)
(* the inversion formula on the line Re z = 2, the smoothed interval weight  *)
(* and the interval factor.                                                  *)
(*                                                                           *)
(* Encoding.                                                                 *)
(*  - The density is stated for v > 0 (HOL sqrt of a negative number is      *)
(*    negative).                                                             *)
(*  - rh_primes_gaussian_weight b v x is defined directly as the integral    *)
(*    of the density over [x - b, x]; RH_PRIMES_GAUSSIAN_WEIGHT_EQ gives it  *)
(*    as the integral of density(x - y) over [0, b].                         *)
(*  - The periodic sum bound RH_PRIMES_GAUSSIAN_WEIGHT_PERIODIC_SUM is       *)
(*    stated over consecutive translates                                     *)
(*      sum over j in 0..n of weight(x + j b) <= 1                           *)
(*    (this gives the bound for every finite set of integer translates:      *)
(*    such a set lies in an interval of integers, and the terms are          *)
(*    nonnegative).                                                          *)
(*  - rh_primes_gaussian_interval_factor b z is defined by its closed form   *)
(*    (exp((z - 1) b) - 1) / (z - 1), and b at z = 1; its integral           *)
(*    representation is RH_PRIMES_GAUSSIAN_INTERVAL_FACTOR_HAS_INTEGRAL.     *)
(*  - Integrals over the real line of complex functions are has_integral     *)
(*    over (:real^1) (variable y : real^1, drop y the real coordinate).      *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Multivariate/poisson_summation.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The Gaussian density of variance v.                                       *)
(* ------------------------------------------------------------------------- *)

let rh_primes_gaussian_density = new_definition
 `rh_primes_gaussian_density (v:real) (x:real) =
        exp(--(x pow 2) / (&2 * v)) / sqrt(&2 * pi * v)`;;

let RH_PRIMES_GAUSSIAN_SQRT_POS = prove
 (`!v. &0 < v ==> &0 < sqrt(&2 * pi * v)`,
  ASM_SMT_TAC[SQRT_POS_LT; REAL_LT_MUL; PI_POS]);;

let RH_PRIMES_GAUSSIAN_DENSITY_NONNEG = prove
 (`!v x. &0 < v ==> &0 <= rh_primes_gaussian_density v x`,
  ASM_SMT_TAC[rh_primes_gaussian_density; REAL_LE_DIV; REAL_EXP_POS_LE;
    RH_PRIMES_GAUSSIAN_SQRT_POS]);;

let RH_PRIMES_GAUSSIAN_DENSITY_ALT = prove
 (`!v. rh_primes_gaussian_density v =
       (\x. exp(--(x pow 2) * inv(&2 * v)) * inv(sqrt(&2 * pi * v)))`,
  REWRITE_TAC[FUN_EQ_THM; rh_primes_gaussian_density; real_div]);;

let RH_PRIMES_GAUSSIAN_DENSITY_CONTINUOUS = prove
 (`!v x. rh_primes_gaussian_density v real_continuous atreal x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[RH_PRIMES_GAUSSIAN_DENSITY_ALT] THEN
  MATCH_MP_TAC REAL_CONTINUOUS_RMUL THEN
  MATCH_MP_TAC(REWRITE_RULE[o_DEF] REAL_CONTINUOUS_ATREAL_COMPOSE) THEN
  ASM_SIMP_TAC[REAL_CONTINUOUS_AT_EXP; REAL_CONTINUOUS_RMUL; REAL_CONTINUOUS_NEG;
    REAL_CONTINUOUS_POW; REAL_CONTINUOUS_AT_ID]);;

let RH_PRIMES_GAUSSIAN_DENSITY_CONTINUOUS_ON = prove
 (`!v s. rh_primes_gaussian_density v real_continuous_on s`,
  SIMP_TAC[REAL_CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN;
           REAL_CONTINUOUS_ATREAL_WITHINREAL;
           RH_PRIMES_GAUSSIAN_DENSITY_CONTINUOUS]);;

let RH_PRIMES_GAUSSIAN_DENSITY_INTEGRAL = prove
 (`!v. &0 < v
       ==> (rh_primes_gaussian_density v has_real_integral &1) (:real)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RH_PRIMES_GAUSSIAN_DENSITY_ALT] THEN
  MP_TAC(SPEC `inv(&2 * v)` HAS_REAL_INTEGRAL_GAUSSIAN) THEN
  ANTS_TAC THENL [MATCH_MP_TAC REAL_LT_INV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `inv(sqrt(&2 * pi * v))` o
    MATCH_MP HAS_REAL_INTEGRAL_RMUL) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `pi / inv(&2 * v) = &2 * pi * v` SUBST1_TAC THENL
   [MP_TAC PI_POS THEN UNDISCH_TAC `&0 < v` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_MUL_RINV; RH_PRIMES_GAUSSIAN_SQRT_POS]);;

let RH_PRIMES_GAUSSIAN_DENSITY_INTEGRABLE = prove
 (`!v a b. rh_primes_gaussian_density v real_integrable_on real_interval[a,b]`,
  SIMP_TAC[REAL_INTEGRABLE_CONTINUOUS; RH_PRIMES_GAUSSIAN_DENSITY_CONTINUOUS_ON]);;

let RH_PRIMES_GAUSSIAN_PI_GE_3 = prove
 (`&3 <= pi`,
  ASM_SMT_TAC[PI_APPROX_32]);;

let RH_PRIMES_GAUSSIAN_DENSITY_LE_EXP = prove
 (`!v x. &1 <= v
         ==> rh_primes_gaussian_density v x <= exp(--(x pow 2) / (&2 * v))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_primes_gaussian_density] THEN
  SUBGOAL_THEN `&0 < v` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= sqrt(&2 * pi * v)` ASSUME_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM SQRT_1] THEN MATCH_MP_TAC SQRT_MONO_LE THEN
    MP_TAC(SPECL [`&2 * pi`; `v - &1`] REAL_LE_MUL) THEN
    MP_TAC RH_PRIMES_GAUSSIAN_PI_GE_3 THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ; RH_PRIMES_GAUSSIAN_SQRT_POS;
    REAL_ARITH `e <= e * s <=> &0 <= e * (s - &1)`] THEN
  ASM_SMT_TAC[REAL_LE_MUL; REAL_EXP_POS_LE]);;

let RH_PRIMES_GAUSSIAN_DENSITY_LE_1 = prove
 (`!v x. &1 <= v ==> rh_primes_gaussian_density v x <= &1`,
  ASM_SMT_TAC[REAL_LE_TRANS; RH_PRIMES_GAUSSIAN_DENSITY_LE_EXP; REAL_EXP_0;
    REAL_EXP_MONO_LE; real_div; REAL_MUL_LNEG; REAL_LE_MUL; REAL_LE_POW_2;
    REAL_LE_INV]);;

(* ------------------------------------------------------------------------- *)
(* The kernel paired with the prime Dirichlet series.                        *)
(* ------------------------------------------------------------------------- *)

let rh_primes_gaussian_kernel = new_definition
 `rh_primes_gaussian_kernel (v:real) (t:real) (z:complex) =
        cexp((z - Cx(&1)) * Cx t + Cx v / Cx(&2) * (z - Cx(&1)) pow 2)`;;

let RH_PRIMES_GAUSSIAN_KERNEL_ALT = prove
 (`!v t. rh_primes_gaussian_kernel v t =
         (\z. cexp((z - Cx(&1)) * Cx t + Cx v / Cx(&2) * (z - Cx(&1)) pow 2))`,
  REWRITE_TAC[FUN_EQ_THM; rh_primes_gaussian_kernel]);;

let RH_PRIMES_GAUSSIAN_KERNEL_HOLOMORPHIC = prove
 (`!v t s. rh_primes_gaussian_kernel v t holomorphic_on s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[RH_PRIMES_GAUSSIAN_KERNEL_ALT; HOLOMORPHIC_ON_DIFFERENTIABLE] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_AT_WITHIN THEN
  COMPLEX_DIFFERENTIABLE_TAC);;

let RH_PRIMES_GAUSSIAN_KERNEL_DIFFERENTIABLE = prove
 (`!v t z. rh_primes_gaussian_kernel v t complex_differentiable at z`,
  MESON_TAC[HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT; OPEN_UNIV; IN_UNIV;
            RH_PRIMES_GAUSSIAN_KERNEL_HOLOMORPHIC]);;

let RH_PRIMES_GAUSSIAN_KERNEL_CONTINUOUS = prove
 (`!v t z. rh_primes_gaussian_kernel v t continuous at z`,
  SIMP_TAC[COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT;
           RH_PRIMES_GAUSSIAN_KERNEL_DIFFERENTIABLE]);;

let RH_PRIMES_GAUSSIAN_NORM_KERNEL = prove
 (`!v t z. norm(rh_primes_gaussian_kernel v t z) =
           exp((Re z - &1) * t + v / &2 * ((Re z - &1) pow 2 - Im z pow 2))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_primes_gaussian_kernel; NORM_CEXP] THEN
  AP_TERM_TAC THEN REWRITE_TAC[GSYM CX_DIV] THEN
  REWRITE_TAC[RE_ADD; RE_MUL_CX; COMPLEX_POW_2; complex_mul; RE; RE_SUB;
              IM_SUB; RE_CX; IM_CX] THEN
  REAL_ARITH_TAC);;

let RH_PRIMES_GAUSSIAN_KERNEL_SHIFT = prove
 (`!v t y z. rh_primes_gaussian_kernel v (t + y) z =
             rh_primes_gaussian_kernel v t z * cexp((z - Cx(&1)) * Cx y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_primes_gaussian_kernel; GSYM CEXP_ADD] THEN
  AP_TERM_TAC THEN REWRITE_TAC[CX_ADD] THEN CONV_TAC COMPLEX_RING);;

let RH_PRIMES_GAUSSIAN_KERNEL_ONE = prove
 (`!v t. rh_primes_gaussian_kernel v t (Cx(&1)) = Cx(&1)`,
  REWRITE_TAC[rh_primes_gaussian_kernel; COMPLEX_SUB_REFL; COMPLEX_MUL_LZERO;
              COMPLEX_POW_ZERO; ARITH_EQ; COMPLEX_MUL_RZERO; COMPLEX_ADD_LID;
              CEXP_0]);;

(* ------------------------------------------------------------------------- *)
(* Gaussian inversion on the line Re z = 2, by completing the square.        *)
(* ------------------------------------------------------------------------- *)

let RH_PRIMES_GAUSSIAN_INVERSION = prove
 (`!v t x. &0 < v
           ==> ((\y. cexp((Cx(&1) - (Cx(&2) + ii * Cx(drop y))) * Cx x) *
                     rh_primes_gaussian_kernel v t (Cx(&2) + ii * Cx(drop y)))
                has_integral Cx(&2 * pi * rh_primes_gaussian_density v (x - t)))
               (:real^1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`v / &2`; `--(ii * Cx((t - x + v) / v))`]
    GAUSSIAN_INTEGRAL_COMPLEX_SHIFT) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `Cx(exp(--((x - t) pow 2) / (&2 * v)))` o
    MATCH_MP HAS_INTEGRAL_COMPLEX_LMUL) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:real^1` THEN
    REWRITE_TAC[rh_primes_gaussian_kernel; CX_EXP; GSYM CEXP_ADD] THEN
    AP_TERM_TAC THEN
    REWRITE_TAC[CX_DIV; CX_NEG; CX_POW; CX_SUB; CX_ADD; CX_MUL] THEN
    SUBGOAL_THEN `~(Cx v = Cx(&0))` MP_TAC THENL
     [REWRITE_TAC[CX_INJ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM CX_MUL; CX_INJ; rh_primes_gaussian_density] THEN
  SUBGOAL_THEN `sqrt(pi / (v / &2)) * sqrt(&2 * pi * v) = &2 * pi` MP_TAC THENL
   [ASM_SIMP_TAC[GSYM SQRT_MUL] THEN
    SUBGOAL_THEN `pi / (v / &2) * &2 * pi * v = (&2 * pi) pow 2` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < v` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    MATCH_MP_TAC POW_2_SQRT THEN MP_TAC PI_POS THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL RH_PRIMES_GAUSSIAN_SQRT_POS) THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC REAL_FIELD);;

(* ------------------------------------------------------------------------- *)
(* Smoothing an interval: the weight W(x) = integral of the density over     *)
(* [x - b, x].                                                               *)
(* ------------------------------------------------------------------------- *)

let rh_primes_gaussian_weight = new_definition
 `rh_primes_gaussian_weight (b:real) (v:real) (x:real) =
        real_integral (real_interval[x - b,x]) (rh_primes_gaussian_density v)`;;

let RH_PRIMES_GAUSSIAN_DENSITY_INTEGRABLE_UNIV = prove
 (`!v. &0 < v ==> rh_primes_gaussian_density v real_integrable_on (:real)`,
  REWRITE_TAC[real_integrable_on] THEN
  MESON_TAC[RH_PRIMES_GAUSSIAN_DENSITY_INTEGRAL]);;

let RH_PRIMES_GAUSSIAN_INTERVAL_MASS = prove
 (`!v a c.
        &0 < v /\ a <= c
        ==> &0 <= real_integral (real_interval[a,c])
                                (rh_primes_gaussian_density v) /\
            real_integral (real_interval[a,c])
                          (rh_primes_gaussian_density v) <= &1 /\
            (&1 <= v
             ==> real_integral (real_interval[a,c])
                               (rh_primes_gaussian_density v) <= c - a)`,
  REPEAT STRIP_TAC THENL
   [ASM_SMT_TAC[REAL_INTEGRAL_POS; RH_PRIMES_GAUSSIAN_DENSITY_INTEGRABLE;
                RH_PRIMES_GAUSSIAN_DENSITY_NONNEG];
    ASM_SMT_TAC[REAL_INTEGRAL_SUBSET_LE;
      RH_PRIMES_GAUSSIAN_DENSITY_INTEGRABLE;
      RH_PRIMES_GAUSSIAN_DENSITY_INTEGRABLE_UNIV; RH_PRIMES_GAUSSIAN_DENSITY_NONNEG;
      REAL_INTEGRAL_UNIQUE; RH_PRIMES_GAUSSIAN_DENSITY_INTEGRAL];
    TRANS_TAC REAL_LE_TRANS `real_integral (real_interval[a,c]) (\x:real. &1)` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[REAL_INTEGRAL_LE; RH_PRIMES_GAUSSIAN_DENSITY_INTEGRABLE;
        REAL_INTEGRABLE_CONST; RH_PRIMES_GAUSSIAN_DENSITY_LE_1];
      ASM_SIMP_TAC[REAL_INTEGRAL_CONST] THEN REAL_ARITH_TAC]]);;

let RH_PRIMES_GAUSSIAN_INTERVAL_COMBINE = prove
 (`!v a c d.
        a <= c /\ c <= d
        ==> real_integral (real_interval[a,c]) (rh_primes_gaussian_density v) +
            real_integral (real_interval[c,d]) (rh_primes_gaussian_density v) =
            real_integral (real_interval[a,d]) (rh_primes_gaussian_density v)`,
  ASM_SMT_TAC[REAL_INTEGRAL_COMBINE; RH_PRIMES_GAUSSIAN_DENSITY_INTEGRABLE]);;

let RH_PRIMES_GAUSSIAN_WEIGHT_NONNEG = prove
 (`!b v x. &0 < v ==> &0 <= rh_primes_gaussian_weight b v x`,
  ASM_SMT_TAC[rh_primes_gaussian_weight; REAL_INTEGRAL_POS;
    RH_PRIMES_GAUSSIAN_DENSITY_INTEGRABLE; RH_PRIMES_GAUSSIAN_DENSITY_NONNEG]);;

let RH_PRIMES_GAUSSIAN_WEIGHT_LIPSCHITZ = prove
 (`!b v x y. &0 <= b /\ &1 <= v
             ==> abs(rh_primes_gaussian_weight b v x -
                     rh_primes_gaussian_weight b v y) <= abs(x - y)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MAP_EVERY (fun t -> SPEC_TAC(t,t)) [`y:real`; `x:real`] THEN
  MATCH_MP_TAC REAL_WLOG_LE THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`y:real`; `x:real`] THEN DISCH_TAC THEN
  REWRITE_TAC[rh_primes_gaussian_weight] THEN
  ASM_CASES_TAC `x - b <= y` THENL
   [MP_TAC(ISPECL [`v:real`; `y - b:real`; `x - b:real`; `y:real`]
      RH_PRIMES_GAUSSIAN_INTERVAL_COMBINE) THEN
    MP_TAC(ISPECL [`v:real`; `x - b:real`; `y:real`; `x:real`]
      RH_PRIMES_GAUSSIAN_INTERVAL_COMBINE) THEN
    ASM_SMT_TAC[RH_PRIMES_GAUSSIAN_INTERVAL_MASS];
    ASM_SMT_TAC[RH_PRIMES_GAUSSIAN_INTERVAL_MASS]]);;

let RH_PRIMES_GAUSSIAN_WEIGHT_PERIODIC_SUM = prove
 (`!b v x n. &0 <= b /\ &0 < v
             ==> sum(0..n) (\j. rh_primes_gaussian_weight b v (x + &j * b)) <= &1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!n. sum(0..n) (\j. rh_primes_gaussian_weight b v (x + &j * b)) =
        real_integral (real_interval[x - b,x + &n * b])
                      (rh_primes_gaussian_density v)`
   (fun th -> REWRITE_TAC[th]) THENL
   [INDUCT_TAC THEN REWRITE_TAC[SUM_CLAUSES_NUMSEG; LE_0] THENL
     [REWRITE_TAC[rh_primes_gaussian_weight; REAL_MUL_LZERO; REAL_ADD_RID];
      ALL_TAC] THEN
    FIRST_X_ASSUM SUBST1_TAC THEN REWRITE_TAC[rh_primes_gaussian_weight;
      GSYM REAL_OF_NUM_SUC; REAL_ARITH `(x + (n + &1) * b) - b = x + n * b`] THEN
    ASM_SMT_TAC[RH_PRIMES_GAUSSIAN_INTERVAL_COMBINE; REAL_LE_MUL];
    ASM_SMT_TAC[RH_PRIMES_GAUSSIAN_INTERVAL_MASS; REAL_LE_MUL]]);;

let RH_PRIMES_GAUSSIAN_WEIGHT_EQ = prove
 (`!b v x. &0 <= b
           ==> ((\y. rh_primes_gaussian_density v (x - y)) has_real_integral
                rh_primes_gaussian_weight b v x) (real_interval[&0,b])`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`rh_primes_gaussian_density v`;
                 `rh_primes_gaussian_weight b v x`; `x - b:real`; `x:real`;
                 `--(&1):real`; `x:real`] HAS_REAL_INTEGRAL_AFFINITY) THEN
  REWRITE_TAC[rh_primes_gaussian_weight] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[HAS_REAL_INTEGRAL_INTEGRAL; RH_PRIMES_GAUSSIAN_DENSITY_INTEGRABLE];
    ALL_TAC] THEN
  MATCH_MP_TAC(MESON[]
   `!f g i j s t. f = g /\ i = j /\ s = t
                  ==> (f has_real_integral i) s ==> (g has_real_integral j) t`) THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[];
    REWRITE_TAC[REAL_ABS_NEG; REAL_ABS_1; REAL_INV_1; REAL_MUL_LID];
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_REAL_INTERVAL] THEN
    X_GEN_TAC `y:real` THEN EQ_TAC THENL
     [ASM_SMT_TAC[];
      STRIP_TAC THEN EXISTS_TAC `x - y:real` THEN
      CONV_TAC(ONCE_DEPTH_CONV REAL_RAT_REDUCE_CONV) THEN ASM_REAL_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The interval factor: the integral of exp((z - 1) y) over [0,b], in closed *)
(* form.                                                                     *)
(* ------------------------------------------------------------------------- *)

let RH_PRIMES_GAUSSIAN_EXP_CMP_1 = prove
 (`!x. (exp x < &1 <=> x < &0) /\ (&1 < exp x <=> &0 < x)`,
  ASM_SMT_TAC[REAL_EXP_0; REAL_EXP_MONO_LT]);;

let rh_primes_gaussian_interval_factor = new_definition
 `rh_primes_gaussian_interval_factor (b:real) (z:complex) =
        if z = Cx(&1) then Cx b
        else (cexp((z - Cx(&1)) * Cx b) - Cx(&1)) / (z - Cx(&1))`;;

let RH_PRIMES_GAUSSIAN_INTERVAL_FACTOR_ONE = prove
 (`!b. rh_primes_gaussian_interval_factor b (Cx(&1)) = Cx b`,
  REWRITE_TAC[rh_primes_gaussian_interval_factor]);;

let RH_PRIMES_GAUSSIAN_INTERVAL_FACTOR_NE_ZERO = prove
 (`!b z. &0 < b /\ Re z < &1
         ==> ~(rh_primes_gaussian_interval_factor b z = Cx(&0))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(z = Cx(&1))` ASSUME_TAC THENL
   [ASM_SMT_TAC[RE_CX]; ALL_TAC] THEN
  UNDISCH_TAC `rh_primes_gaussian_interval_factor b z = Cx(&0)` THEN
  ASM_REWRITE_TAC[rh_primes_gaussian_interval_factor; complex_div;
                  COMPLEX_ENTIRE; COMPLEX_INV_EQ_0; COMPLEX_SUB_0] THEN
  DISCH_THEN(MP_TAC o AP_TERM `norm:complex->real`) THEN
  REWRITE_TAC[NORM_CEXP; COMPLEX_NORM_CX; REAL_ABS_NUM; complex_mul; RE; RE_SUB;
    RE_CX; IM_CX; IM_SUB] THEN
  MP_TAC(SPECL [`&1 - Re z`; `b:real`] REAL_LT_MUL) THEN
  ASM_SMT_TAC[RH_PRIMES_GAUSSIAN_EXP_CMP_1]);;

let RH_PRIMES_GAUSSIAN_INTERVAL_FACTOR_CNJ = prove
 (`!b z. rh_primes_gaussian_interval_factor b (cnj z) =
         cnj(rh_primes_gaussian_interval_factor b z)`,
  ASM_SMT_TAC[rh_primes_gaussian_interval_factor; CNJ_EQ_CX; CNJ_DIV;
    CNJ_SUB; CNJ_CEXP; CNJ_MUL]);;

let RH_PRIMES_GAUSSIAN_INTERVAL_FACTOR_POS = prove
 (`!b z. &0 < b /\ Im z = &0
         ==> &0 < Re(rh_primes_gaussian_interval_factor b z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `z = Cx(Re z)` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_EQ; RE_CX; IM_CX]; ALL_TAC] THEN
  SPEC_TAC(`Re z`,`x:real`) THEN GEN_TAC THEN
  REWRITE_TAC[rh_primes_gaussian_interval_factor; CX_INJ] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[RE_CX; GSYM CX_SUB; GSYM CX_MUL; GSYM CX_EXP;
    GSYM CX_DIV] THEN
  ASM_CASES_TAC `x < &1` THENL
   [SUBGOAL_THEN
     `(exp((x - &1) * b) - &1) / (x - &1) = (&1 - exp((x - &1) * b)) / (&1 - x)`
    SUBST1_TAC THENL
     [UNDISCH_TAC `~(x = &1)` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LT_DIV THEN CONJ_TAC THENL
     [REWRITE_TAC[REAL_SUB_LT; RH_PRIMES_GAUSSIAN_EXP_CMP_1;
        REAL_ARITH `a * b < &0 <=> &0 < (--a) * b`] THEN
      MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ASM_SMT_TAC[REAL_LT_DIV; RH_PRIMES_GAUSSIAN_EXP_CMP_1; REAL_LT_MUL]]);;

let RH_PRIMES_GAUSSIAN_INTERVAL_FACTOR_HAS_INTEGRAL = prove
 (`!b z. &0 <= b
         ==> ((\y. cexp((z - Cx(&1)) * Cx(drop y))) has_integral
              rh_primes_gaussian_interval_factor b z)
             (interval[lift(&0),lift b])`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_primes_gaussian_interval_factor] THEN
  COND_CASES_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_SUB_REFL; COMPLEX_MUL_LZERO; CEXP_0] THEN
    MP_TAC(ISPECL [`lift(&0)`; `lift b`; `Cx(&1)`] HAS_INTEGRAL_CONST) THEN
    ASM_SMT_TAC[CONTENT_1; LIFT_DROP; COMPLEX_CMUL; COMPLEX_MUL_RID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\y:real^1. cexp((z - Cx(&1)) * Cx(drop y)) / (z - Cx(&1))`;
                 `\y:real^1. cexp((z - Cx(&1)) * Cx(drop y))`;
                 `lift(&0)`; `lift b`] FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
  REWRITE_TAC[LIFT_DROP] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:real^1` THEN DISCH_TAC THEN
    MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_AT_WITHIN THEN
    MP_TAC(BETA_RULE(INST
     [`\w. cexp((z - Cx(&1)) * w) / (z - Cx(&1))`,`f:complex->complex`;
      `cexp((z - Cx(&1)) * Cx(drop y))`,`f':complex`;
      `y:real^1`,`a:real^1`] HAS_VECTOR_DERIVATIVE_REAL_COMPLEX)) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    COMPLEX_DIFF_TAC THEN
    UNDISCH_TAC `~(z = Cx(&1))` THEN CONV_TAC COMPLEX_FIELD;
    REWRITE_TAC[COMPLEX_MUL_RZERO; CEXP_0] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    UNDISCH_TAC `~(z = Cx(&1))` THEN CONV_TAC COMPLEX_FIELD]);;

let RH_PRIMES_GAUSSIAN_RESIDUE_KERNEL_INTEGRAL = prove
 (`!b v t z r.
        &0 <= b
        ==> ((\y. Re(r * rh_primes_gaussian_kernel v (t + y) z))
             has_real_integral
             Re(r * rh_primes_gaussian_interval_factor b z *
                rh_primes_gaussian_kernel v t z)) (real_interval[&0,b])`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_PRIMES_GAUSSIAN_INTERVAL_FACTOR_HAS_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `r * rh_primes_gaussian_kernel v t z` o
    MATCH_MP HAS_INTEGRAL_COMPLEX_LMUL) THEN
  REWRITE_TAC[GSYM IMAGE_LIFT_REAL_INTERVAL] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o MATCH_MP HAS_REAL_INTEGRAL_RE_IM) THEN
  REWRITE_TAC[LIFT_DROP; RH_PRIMES_GAUSSIAN_KERNEL_SHIFT; COMPLEX_MUL_AC]);;
