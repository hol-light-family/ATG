(* ========================================================================= *)
(* Gaussian inversion on the line of absolute convergence Re z = 2: for a    *)
(* Dirichlet series D of prime weights w (w includes the analogue of         *)
(* log p / p) the integral of D times the kernel along Re z = 2 is the sum   *)
(* over primes of w(p) density(log p - t).                                   *)
(*                                                                           *)
(* Encoding.                                                                 *)
(*  - Primes are the numbers p with prime p; prime sums are series over      *)
(*    {p | prime p} (sums, real_sums).                                       *)
(*  - HOL sums do not imply absolute convergence, so the lemmas take,        *)
(*    besides rh_primes_gaussian_at_two D w, the hypothesis                  *)
(*      real_summable {p | prime p} (\p. abs(w p) * exp(--log(&p))).         *)
(*  - rh_primes_gaussian_vertical f is the integral over (:real^1) of        *)
(*    f(2 + i y) divided by 2 pi (complex valued).                           *)
(*  - RH_PRIMES_GAUSSIAN_VERTICAL_LE takes a finite set s of primes          *)
(*    (s SUBSET {p | prime p}).                                              *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)
(* Pruned for this repository: 11 of the 12 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Library/prime.ml";;
needs "Multivariate/mellin.ml";;
needs "RH/rh_primes_gaussian_kernel.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The integral along the vertical line Re z = 2, divided by 2 pi.           *)
(* ------------------------------------------------------------------------- *)

let rh_primes_gaussian_vertical = new_definition
 `rh_primes_gaussian_vertical (f:complex->complex) =
        integral (:real^1) (\y. f(Cx(&2) + ii * Cx(drop y))) / Cx(&2 * pi)`;;

(* ------------------------------------------------------------------------- *)
(* The Dirichlet series D of the weight w on the line Re z = 2.              *)
(* ------------------------------------------------------------------------- *)

let rh_primes_gaussian_at_two = new_definition
 `rh_primes_gaussian_at_two (D:complex->complex) (w:num->real) <=>
        !z. Re z = &2
            ==> ((\p. Cx(w p) * cexp((Cx(&1) - z) * Cx(log(&p)))) sums D z)
                {p | prime p}`;;

let rh_primes_gaussian_mass_two = new_definition
 `rh_primes_gaussian_mass_two (w:num->real) =
        real_infsum {p | prime p} (\p. abs(w p) * exp(--log(&p)))`;;

let RH_PRIMES_GAUSSIAN_MASS_TWO_NONNEG = prove
 (`!w. real_summable {p | prime p} (\p. abs(w p) * exp(--log(&p)))
       ==> &0 <= rh_primes_gaussian_mass_two w`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_primes_gaussian_mass_two] THEN
  ASM_SMT_TAC[REAL_SERIES_LE; REAL_SERIES_0; REAL_SUMS_INFSUM; REAL_LE_MUL;
              REAL_EXP_POS_LE]);;

let RH_PRIMES_GAUSSIAN_NORM_TERM = prove
 (`!w p z. Re z = &2
           ==> norm(Cx(w p) * cexp((Cx(&1) - z) * Cx(log(&p)))) =
               abs(w p) * exp(--log(&p))`,
  ASM_SMT_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; NORM_CEXP; complex_mul; RE; RE_SUB;
    RE_CX; IM_CX]);;

let RH_PRIMES_GAUSSIAN_SERIES_NORM_BOUND = prove
 (`!(f:num->complex) l g s.
        (f sums l) s /\ real_summable s g /\
        (!n. n IN s ==> norm(f n) <= g n)
        ==> norm l <= real_infsum s g`,
  REWRITE_TAC[sums] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPEC `sequentially` LIM_NORM_UBOUND) THEN
  EXISTS_TAC `\n. vsum(s INTER (0..n)) (f:num->complex)` THEN
  ASM_SMT_TAC[TRIVIAL_LIMIT_SEQUENTIALLY; EVENTUALLY_SEQUENTIALLY; VSUM_NORM_LE;
    FINITE_INTER; FINITE_NUMSEG; REAL_PARTIAL_SUMS_LE_INFSUM;
    NORM_POS_LE]);;

let RH_PRIMES_GAUSSIAN_AT_TWO_BOUND = prove
 (`!D w z. rh_primes_gaussian_at_two D w /\
           real_summable {p | prime p} (\p. abs(w p) * exp(--log(&p))) /\
           Re z = &2
           ==> norm(D z) <= rh_primes_gaussian_mass_two w`,
  REWRITE_TAC[rh_primes_gaussian_at_two; rh_primes_gaussian_mass_two] THEN
  ASM_SMT_TAC[RH_PRIMES_GAUSSIAN_SERIES_NORM_BOUND; RH_PRIMES_GAUSSIAN_NORM_TERM]);;

(* ------------------------------------------------------------------------- *)
(* The kernel on the line Re z = 2.                                          *)
(* ------------------------------------------------------------------------- *)

let RH_PRIMES_GAUSSIAN_NORM_KERNEL_TWO = prove
 (`!v t y. norm(rh_primes_gaussian_kernel v t (Cx(&2) + ii * Cx y)) =
           exp(t + v / &2) * exp(--(v / &2 * y pow 2))`,
  REWRITE_TAC[RH_PRIMES_GAUSSIAN_NORM_KERNEL; GSYM REAL_EXP_ADD; RE_ADD; IM_ADD;
    RE_CX; IM_CX; RE_MUL_II; IM_MUL_II] THEN
  REPEAT GEN_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC);;

let RH_PRIMES_GAUSSIAN_HAS_INTEGRAL_GAUSSIAN = prove
 (`!c. &0 < c
       ==> ((\y. lift(exp(--(c * drop y pow 2)))) has_integral
            lift(sqrt(pi / c))) (:real^1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL HAS_REAL_INTEGRAL_GAUSSIAN) THEN
  ASM_REWRITE_TAC[has_real_integral; IMAGE_LIFT_UNIV; o_DEF]);;

(* ------------------------------------------------------------------------- *)
(* Gaussian inversion against the Dirichlet series on the line at 2, moving  *)
(* the series through the integral.                                          *)
(* ------------------------------------------------------------------------- *)

let RH_PRIMES_GAUSSIAN_HAS_SUM_DENSITY = prove
 (`!D w v t.
        rh_primes_gaussian_at_two D w /\
        real_summable {p | prime p} (\p. abs(w p) * exp(--log(&p))) /\
        &0 < v
        ==> (\y. D(Cx(&2) + ii * Cx(drop y)) *
                 rh_primes_gaussian_kernel v t (Cx(&2) + ii * Cx(drop y)))
            absolutely_integrable_on (:real^1) /\
            ((\p. w p * rh_primes_gaussian_density v (log(&p) - t)) real_sums
             Re(rh_primes_gaussian_vertical
                 (\z. D z * rh_primes_gaussian_kernel v t z))) {p | prime p}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\p:num y:real^1. Cx(w p) *
       cexp((Cx(&1) - (Cx(&2) + ii * Cx(drop y))) * Cx(log(&p))) *
       rh_primes_gaussian_kernel v t (Cx(&2) + ii * Cx(drop y))`;
    `\y:real^1. D(Cx(&2) + ii * Cx(drop y)) *
                rh_primes_gaussian_kernel v t (Cx(&2) + ii * Cx(drop y))`;
    `(:real^1)`; `{p | prime p}`] ABSOLUTELY_INTEGRABLE_SERIES) THEN
  SUBGOAL_THEN
   `!p y. norm(Cx(w p) *
               cexp((Cx(&1) - (Cx(&2) + ii * Cx(drop y))) * Cx(log(&p))) *
               rh_primes_gaussian_kernel v t (Cx(&2) + ii * Cx(drop y))) =
          (abs(w p) * exp(--log(&p))) *
          (exp(t + v / &2) * exp(--(v / &2 * drop y pow 2)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[COMPLEX_MUL_ASSOC; COMPLEX_NORM_MUL;
                RH_PRIMES_GAUSSIAN_NORM_KERNEL_TWO; RH_PRIMES_GAUSSIAN_NORM_TERM;
                RE_ADD; RE_CX; RE_MUL_II; IM_CX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. integral (:real^1)
         (\y. Cx(w p) *
              cexp((Cx(&1) - (Cx(&2) + ii * Cx(drop y))) * Cx(log(&p))) *
              rh_primes_gaussian_kernel v t (Cx(&2) + ii * Cx(drop y))) =
        Cx(w p) * Cx(&2 * pi * rh_primes_gaussian_density v (log(&p) - t)) /\
        (\y. Cx(w p) *
              cexp((Cx(&1) - (Cx(&2) + ii * Cx(drop y))) * Cx(log(&p))) *
              rh_primes_gaussian_kernel v t (Cx(&2) + ii * Cx(drop y)))
        integrable_on (:real^1)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(SPECL [`v:real`; `t:real`; `log(&(p:num))`]
      RH_PRIMES_GAUSSIAN_INVERSION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `Cx((w:num->real) p)` o
      MATCH_MP HAS_INTEGRAL_COMPLEX_LMUL) THEN
    SMT_TAC[INTEGRAL_UNIQUE; integrable_on];
    ALL_TAC] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [X_GEN_TAC `p:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_INTEGRABLE_BOUND THEN
      EXISTS_TAC `\y:real^1. lift((abs((w:num->real) p) * exp(--log(&p))) *
                     (exp(t + v / &2) * exp(--(v / &2 * drop y pow 2))))` THEN
      ASM_REWRITE_TAC[LIFT_DROP; REAL_LE_REFL] THEN
      REWRITE_TAC[LIFT_CMUL] THEN MATCH_MP_TAC INTEGRABLE_CMUL THEN
      MATCH_MP_TAC INTEGRABLE_CMUL THEN ASM_SMT_TAC[integrable_on;
        RH_PRIMES_GAUSSIAN_HAS_INTEGRAL_GAUSSIAN];
      SUBGOAL_THEN
       `!n. drop(integral (:real^1)
              (\x. lift(norm(Cx(w n) *
                    cexp((Cx(&1) - (Cx(&2) + ii * Cx(drop x))) * Cx(log(&n))) *
                    rh_primes_gaussian_kernel v t (Cx(&2) + ii * Cx(drop x)))))) =
            (abs(w n) * exp(--log(&n))) *
            (exp(t + v / &2) * sqrt(pi / (v / &2)))`
      (fun th -> REWRITE_TAC[th]) THENL
       [GEN_TAC THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC(MESON[LIFT_DROP] `x = lift y ==> drop x = y`) THEN
        MATCH_MP_TAC INTEGRAL_UNIQUE THEN
        REWRITE_TAC[LIFT_CMUL] THEN
        MATCH_MP_TAC HAS_INTEGRAL_CMUL THEN MATCH_MP_TAC HAS_INTEGRAL_CMUL THEN
        ASM_SMT_TAC[RH_PRIMES_GAUSSIAN_HAS_INTEGRAL_GAUSSIAN];
        MATCH_MP_TAC REAL_SUMMABLE_RMUL THEN ASM_REWRITE_TAC[]];
      X_GEN_TAC `y:real^1` THEN DISCH_TAC THEN REWRITE_TAC[COMPLEX_MUL_ASSOC] THEN
      MATCH_MP_TAC SERIES_COMPLEX_RMUL THEN
      ASM_SMT_TAC[rh_primes_gaussian_at_two; RE_ADD; RE_CX; RE_MUL_II; IM_CX]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP REAL_SUMS_RE) THEN
  REWRITE_TAC[o_DEF; GSYM CX_MUL; RE_CX; rh_primes_gaussian_vertical; RE_DIV_CX] THEN
  DISCH_THEN(MP_TAC o SPEC `inv(&2 * pi)` o MATCH_MP REAL_SERIES_RMUL) THEN
  REWRITE_TAC[real_div] THEN MATCH_MP_TAC EQ_IMP THEN
  AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN MP_TAC PI_POS THEN
  CONV_TAC REAL_FIELD);;

(* ------------------------------------------------------------------------- *)
(* Truncation of the prime sum.                                              *)
(* ------------------------------------------------------------------------- *)

let RH_PRIMES_GAUSSIAN_VERTICAL_LE = prove
 (`!D w v t E s.
        rh_primes_gaussian_at_two D w /\
        real_summable {p | prime p} (\p. abs(w p) * exp(--log(&p))) /\
        &0 < v /\ &0 <= E /\ FINITE s /\ s SUBSET {p | prime p} /\
        (!p. prime p /\ ~(p IN s)
             ==> rh_primes_gaussian_density v (log(&p) - t) <=
                 exp(--log(&p)) * E)
        ==> Re(rh_primes_gaussian_vertical
                (\z. D z * rh_primes_gaussian_kernel v t z)) <=
            sum s (\p. w p * rh_primes_gaussian_density v (log(&p) - t)) +
            rh_primes_gaussian_mass_two w * E`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REAL_SERIES_LE THEN MAP_EVERY EXISTS_TAC [`\p. w p *
    rh_primes_gaussian_density v (log(&p) - t)`;
    `\p. (if p IN s then w p * rh_primes_gaussian_density v (log(&p) - t) else &0) +
    (abs(w p) * exp(--log(&p))) * E`; `{p | prime p}`] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[RH_PRIMES_GAUSSIAN_HAS_SUM_DENSITY];
    MATCH_MP_TAC REAL_SERIES_ADD THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`\p. if p IN s then w p * rh_primes_gaussian_density v (log(&p) - t)
             else &0`; `s:num->bool`; `{p | prime p}`]
        REAL_SERIES_FINITE_SUPPORT) THEN
      SUBGOAL_THEN `s INTER {p | prime p} = s` SUBST1_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[rh_primes_gaussian_mass_two; REAL_SERIES_RMUL; REAL_SUMS_INFSUM]];
    X_GEN_TAC `p:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 <= (abs(w p) * exp(--log(&p))) * E` ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_MUL; REAL_ABS_POS; REAL_EXP_POS_LE]; ALL_TAC] THEN
    COND_CASES_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_ADD_LID; GSYM REAL_MUL_ASSOC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `abs(w p) * rh_primes_gaussian_density v (log(&p) - t)` THEN
    ASM_SMT_TAC[REAL_LE_LMUL; RH_PRIMES_GAUSSIAN_DENSITY_NONNEG]]);;
