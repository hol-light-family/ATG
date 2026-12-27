(* ========================================================================= *)
(* Unit projections of the Bose measure and hinge integrals. The projection  *)
(* of the Bose measure at t onto a unit vector has density                   *)
(* rh_bose_measure_axis t |x|; the mass above a threshold a > 0 is           *)
(* rh_bose_measure_tail t a; the hinge integral of (u.P - a)+ is             *)
(* norm(u) rh_bose_measure_potential t (a / norm u).                         *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_measure_defs.ml and                              *)
(* RH/rh_pressure_measure_hyperbolic.ml). The Bose measure is the            *)
(* integration data rh_bose_integrable t and rh_bose_integral t              *)
(* (real-valued integrands); the kernel, the density, the projected          *)
(* density, the mass above a threshold and the potential are                 *)
(* rh_bose_measure_kernel, _density, _axis, _tail, _potential. Inner         *)
(* products are dot, positive parts are max x (&0).                          *)
(*  - RH_BOSE_MEASURE_PROJECTION is stated for real-valued measurable f:     *)
(*    Bose integrability of f(u dot P) is absolute integrability of          *)
(*    rh_bose_measure_axis t (abs x) * f x on the real line, and the         *)
(*    integrals agree.                                                       *)
(*  - RH_BOSE_MEASURE_MASS (the measure of the half plane a < u dot P) is    *)
(*    stated with the indicator: integrable with integral                    *)
(*    rh_bose_measure_tail t a.                                              *)
(*  - RH_BOSE_MEASURE_LINTEGRAL_HINGE states integrability together with     *)
(*    the integral; RH_BOSE_MEASURE_INTEGRABLE_HINGE (for every t) and       *)
(*    RH_BOSE_MEASURE_INTEGRAL_HINGE state the two separately.               *)
(*  - RH_BOSE_MEASURE_POTENTIAL_NONNEG assumes a > 0: at a = 0 the           *)
(*    potential is - log 0, which is unspecified.                            *)
(*  - Proof (helpers RH_BOSE_PROJ_...): rotation of u to the first basis     *)
(*    vector (RH_BOSE_PROJ_ORTHOGONAL_CHANGE, _ROTATION), Fubini/Tonelli in  *)
(*    the plane (RH_BOSE_PROJ_FUBINI), and the marginal of the density       *)
(*    along a line, which is rh_bose_measure_axis t |x|                      *)
(*    (RH_BOSE_PROJ_MARGINAL: polar coordinates in the (y,z) plane and an    *)
(*    improper fundamental theorem of calculus); the density is measurable   *)
(*    since it is continuous off the origin (dominated convergence). The     *)
(*    change between real^2 and real^(1,1)finite_sum (RH_BOSE_PROJ_TWIZZLE,  *)
(*    _LAMBDA_COMPONENTS) is that of RH/rh_angular_defs.ml.                  *)
(*  - The linear and monotone laws of the Bose integral stand after          *)
(*    RH_BOSE_PROJ_DENSITY_NONNEG: RH_BOSE_INSERTION_EXT_INTEGRABLE_ZERO,    *)
(*    _INTEGRAL_MONO, _INTEGRABLE_SUB, _INTEGRAL_SUB, _INTEGRABLE_CMUL,      *)
(*    _INTEGRAL_CMUL.                                                        *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_pressure_measure_hyperbolic.ml";;
needs "RH/rh_angular_defs.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_BOSE_PROJ_IMPROPER_FTC_VEC = prove
 (`!FF g a.
        (!x. a <= x ==> ((\x. --(FF x)) has_real_derivative g x) (atreal x)) /\
        (!x. a <= x ==> &0 <= g x) /\
        (FF ---> &0) at_posinfinity
        ==> (\x:real^1. if a <= drop x then lift(g(drop x)) else vec 0)
              absolutely_integrable_on (:real^1) /\
            integral (:real^1)
              (\x. if a <= drop x then lift(g(drop x)) else vec 0) =
            lift(FF a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!b. a <= b
        ==> ((\x:real^1. lift(g(drop x))) has_integral lift(FF a - FF b))
            (interval[lift a,lift b])`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`\x:real. --((FF:real->real) x)`; `g:real->real`;
                   `a:real`; `b:real`] REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[IN_REAL_INTERVAL; HAS_REAL_DERIVATIVE_ATREAL_WITHIN];
      REWRITE_TAC[HAS_REAL_INTEGRAL; o_DEF; REAL_ARITH `--x - --y = y - x`]];
    ALL_TAC] THEN
  SUBGOAL_THEN `((\k. lift((FF:real->real)(a + &k))) --> vec 0) sequentially`
  ASSUME_TAC THENL
   [UNDISCH_TAC `((FF:real->real) ---> &0) at_posinfinity` THEN
    REWRITE_TAC[REALLIM_AT_POSINFINITY; LIM_SEQUENTIALLY; DIST_0; NORM_LIFT;
      REAL_SUB_RZERO] THEN DISCH_TAC THEN
    X_GEN_TAC `d:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `d:real`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `B:real`) THEN
    MP_TAC(SPEC `B - a:real` REAL_ARCH_SIMPLE) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. integral (:real^1)
          (\x. if x IN interval[lift a,lift(a + &k)]
               then lift(g(drop x)) else vec 0) =
        lift((FF:real->real) a) - lift(FF(a + &k))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[LIFT_SUB; INTEGRAL_UNIQUE; HAS_INTEGRAL_RESTRICT_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\k. lift((FF:real->real) a) - lift(FF(a + &k))) --> lift(FF a)) sequentially`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `lift((FF:real->real) a) = lift(FF a) - vec 0`
      (fun th -> GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [th]) THENL
     [REWRITE_TAC[VECTOR_SUB_RZERO]; ALL_TAC] THEN
    MATCH_MP_TAC LIM_SUB THEN ASM_REWRITE_TAC[LIM_CONST];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\k x:real^1. if x IN interval[lift a,lift(a + &k)]
                  then lift(g(drop x)) else vec 0`;
    `\x:real^1. if a <= drop x then lift(g(drop x)) else vec 0`;
    `(:real^1)`] MONOTONE_CONVERGENCE_INCREASING) THEN
  REWRITE_TAC[IN_UNIV] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[INTEGRABLE_RESTRICT_UNIV; integrable_on];
      ASM_SMT_TAC[IN_INTERVAL_1; LIFT_DROP; DROP_VEC];
      X_GEN_TAC `x:real^1` THEN MATCH_MP_TAC LIM_EVENTUALLY THEN
      REWRITE_TAC[EVENTUALLY_SEQUENTIALLY; IN_INTERVAL_1; LIFT_DROP] THEN
      MP_TAC(SPEC `drop(x:real^1) - a` REAL_ARCH_SIMPLE) THEN
      ASM_SMT_TAC[];
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC BOUNDED_SUBSET THEN
      EXISTS_TAC `IMAGE (\k. lift((FF:real->real) a) - lift(FF(a + &k))) (:num)` THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[CONVERGENT_IMP_BOUNDED];
        SET_TAC[]]];
    STRIP_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[NONNEGATIVE_ABSOLUTELY_INTEGRABLE; DIMINDEX_1; drop; LIFT_DROP;
       DROP_VEC];
      MATCH_MP_TAC(ISPEC `sequentially` LIM_UNIQUE) THEN
      EXISTS_TAC
       `\k. integral (:real^1)
              (\x. if x IN interval[lift a,lift(a + &k)]
                   then lift(g(drop x)) else vec 0)` THEN
      ASM_REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY]]]);;

let RH_BOSE_PROJ_KERNEL_CONTINUOUS = prove
 (`!t r. &0 < t /\ &0 < r ==> rh_bose_measure_kernel t real_continuous atreal r`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_DIFFERENTIABLE_IMP_CONTINUOUS_ATREAL THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM ETA_AX] THEN
  REWRITE_TAC[rh_bose_measure_kernel] THEN REAL_DIFFERENTIABLE_TAC THEN
  ASM_SMT_TAC[RH_BOSE_SINH_POS; REAL_LT_DIV; REAL_ENTIRE; REAL_POW_EQ_0; PI_POS]);;

let RH_BOSE_PROJ_NORM_POLAR_POINT = prove
 (`!r t. norm(Cx r * cexp(ii * Cx t)) = abs r`,
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; NORM_CEXP; RE_MUL_II; IM_CX;
              REAL_NEG_0; REAL_EXP_0; REAL_MUL_RID]);;

let RH_BOSE_PROJ_RADIAL_PLANE = prove
 (`!h. (!r. &0 <= h r) /\ (\w:real^2. lift(h(norm w))) measurable_on (:real^2)
       ==> ((\w:real^2. lift(h(norm w))) absolutely_integrable_on (:real^2) <=>
            (\r:real^1. if &0 <= drop r then lift(&2 * pi * drop r * h(drop r))
                        else vec 0) integrable_on (:real^1)) /\
           ((\w:real^2. lift(h(norm w))) absolutely_integrable_on (:real^2)
            ==> integral (:real^2) (\w. lift(h(norm w))) =
                integral (:real^1)
                  (\r. if &0 <= drop r then lift(&2 * pi * drop r * h(drop r))
                       else vec 0))`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `content(interval[vec 0,lift(&2 * pi)]) = &2 * pi`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[PI_POS; CONTENT_1; DROP_VEC; LIFT_DROP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. (\r:real^1. if r IN {r | &0 <= drop r}
                    then (&2 * pi) % (drop r % lift(c(abs(drop r))))
                    else vec 0) =
        (\r. if &0 <= drop r then lift(&2 * pi * drop r * c(drop r)) else vec 0)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[LIFT_CMUL];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[FUBINI_TONELLI_POLAR; RH_BOSE_PROJ_NORM_POLAR_POINT;
      ABSOLUTELY_INTEGRABLE_CONST; INTEGRAL_CONST; NORM_LIFT; EMPTY_GSPEC;
      NEGLIGIBLE_EMPTY] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM INTEGRABLE_RESTRICT_UNIV] THEN
    SUBGOAL_THEN `!r:real. abs(h r) = h r` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_REWRITE_TAC[REAL_ABS_REFL]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `h:real->real`) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]);
    DISCH_TAC THEN
    MP_TAC(ISPEC `\w:real^2. lift(h(norm w))` FUBINI_POLAR) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[RH_BOSE_PROJ_NORM_POLAR_POINT; INTEGRAL_CONST] THEN
    ASM_SMT_TAC[INTEGRAL_RESTRICT_UNIV]]);;

let RH_BOSE_PROJ_DENSITY_NONNEG = prove
 (`!t p. &0 <= rh_bose_measure_density t p`,
  ASM_SMT_TAC[rh_bose_measure_density; REAL_INTEGRAL_POS;
    ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE]);;

let RH_BOSE_INSERTION_EXT_INTEGRABLE_ZERO = prove
 (`!t. rh_bose_integrable t (\p:real^2. &0) /\ rh_bose_integral t (\p:real^2. &0) = &0`,
  REWRITE_TAC[rh_bose_integrable; rh_bose_integral; REAL_MUL_RZERO; LIFT_NUM;
              INTEGRAL_0; DROP_VEC; ABSOLUTELY_INTEGRABLE_0; COND_ID]);;

let RH_BOSE_INSERTION_EXT_INTEGRAL_MONO = prove
 (`!t (f:real^2->real) g.
        rh_bose_integrable t f /\ rh_bose_integrable t g /\ (!p. f p <= g p)
        ==> rh_bose_integral t f <= rh_bose_integral t g`,
  ASM_SMT_TAC[rh_bose_integral; rh_bose_integrable; INTEGRAL_DROP_LE;
    ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE; LIFT_DROP; REAL_LE_LMUL;
    RH_BOSE_PROJ_DENSITY_NONNEG]);;

let RH_BOSE_INSERTION_EXT_INTEGRABLE_SUB = prove
 (`!t (f:real^2->real) g.
        rh_bose_integrable t f /\ rh_bose_integrable t g
        ==> rh_bose_integrable t (\p. f p - g p)`,
  ASM_SIMP_TAC[rh_bose_integrable; REAL_SUB_LDISTRIB; LIFT_SUB;
    ABSOLUTELY_INTEGRABLE_SUB]);;

let RH_BOSE_INSERTION_EXT_INTEGRAL_SUB = prove
 (`!t (f:real^2->real) g.
        rh_bose_integrable t f /\ rh_bose_integrable t g
        ==> rh_bose_integral t (\p. f p - g p) =
            rh_bose_integral t f - rh_bose_integral t g`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[rh_bose_integral; RH_BOSE_INSERTION_EXT_INTEGRABLE_SUB] THEN
  COND_CASES_TAC THEN REWRITE_TAC[REAL_SUB_REFL] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[rh_bose_integrable]) THEN
  ASM_SIMP_TAC[REAL_SUB_LDISTRIB; LIFT_SUB; INTEGRAL_SUB;
    ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE;
    DROP_SUB]);;

let RH_BOSE_INSERTION_EXT_INTEGRABLE_CMUL = prove
 (`!t c (f:real^2->real).
        rh_bose_integrable t f ==> rh_bose_integrable t (\p. c * f p)`,
  REWRITE_TAC[rh_bose_integrable] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\p:real^2. lift(rh_bose_measure_density t p * c * f p)) =
                (\p. c % lift(rh_bose_measure_density t p * f p))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[LIFT_CMUL];
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_CMUL THEN ASM_SIMP_TAC[]]);;

let RH_BOSE_INSERTION_EXT_INTEGRAL_CMUL = prove
 (`!t c (f:real^2->real).
        rh_bose_integrable t f
        ==> rh_bose_integral t (\p. c * f p) = c * rh_bose_integral t f`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[rh_bose_integral; RH_BOSE_INSERTION_EXT_INTEGRABLE_CMUL] THEN
  COND_CASES_TAC THEN REWRITE_TAC[REAL_MUL_RZERO] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[rh_bose_integrable]) THEN
  SUBGOAL_THEN `(\p:real^2. lift(rh_bose_measure_density t p * c * f p)) =
                (\p. c % lift(rh_bose_measure_density t p * f p))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[LIFT_CMUL];
    ASM_SIMP_TAC[INTEGRAL_CMUL; ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE; DROP_CMUL]]);;

let RH_BOSE_PROJ_AXIS_NONNEG = prove
 (`!t x. &0 <= rh_bose_measure_axis t x`,
  ASM_SMT_TAC[rh_bose_measure_axis; REAL_LE_DIV; REAL_LE_MUL; REAL_LE_POW_2]);;

let RH_BOSE_PROJ_AXIS_ABS = prove
 (`!t x. rh_bose_measure_axis t (abs x) = rh_bose_measure_axis t x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_bose_measure_axis; real_abs] THEN
  ASM_SMT_TAC[]);;

let RH_BOSE_PROJ_TWIZZLE = prove
 (`!H:real^2->real^1.
        (H absolutely_integrable_on (:real^2) <=>
         (\p:real^(1,1)finite_sum. H(lambda i. p$i)) absolutely_integrable_on
         (:real^(1,1)finite_sum)) /\
        integral (:real^2) H =
        integral (:real^(1,1)finite_sum) (\p. H(lambda i. p$i))`,
  MATCH_ACCEPT_TAC RH_RADIAL_TWIZZLE);;

let RH_BOSE_PROJ_LAMBDA_PASTECART = prove
 (`!y z:real^1. ((lambda i. (pastecart y z)$i):real^2) = vector[drop y; drop z]`,
  ASM_SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_2; VECTOR_2; pastecart;
    DIMINDEX_FINITE_SUM; DIMINDEX_1; ARITH; drop]);;

let RH_BOSE_PROJ_NORM_VECTOR_POW = prove
 (`!a b. norm(vector[a;b]:real^2) pow 2 = a pow 2 + b pow 2`,
  REWRITE_TAC[NORM_POW_2; DOT_2; VECTOR_2; REAL_POW_2]);;

let RH_BOSE_PROJ_KERNEL_SQRT_CONTINUOUS = prove
 (`!t r. &0 < t /\ &0 < r
         ==> (\r. max (rh_bose_measure_kernel t (sqrt r)) (&0))
             real_continuous (atreal r)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_CONTINUOUS_MAX THEN
  REWRITE_TAC[REAL_CONTINUOUS_CONST] THEN
  SUBGOAL_THEN `(\r. rh_bose_measure_kernel t (sqrt r)) =
                rh_bose_measure_kernel t o sqrt` SUBST1_TAC THENL
   [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  ASM_SMT_TAC[REAL_CONTINUOUS_ATREAL_COMPOSE; REAL_CONTINUOUS_AT_SQRT;
    RH_BOSE_PROJ_KERNEL_CONTINUOUS; SQRT_POS_LT]);;

let RH_BOSE_PROJ_KERNEL_COMPOSE_CONTINUOUS = prove
 (`!t (g:real^N->real) w.
        &0 < t /\ g real_continuous (at w) /\ &0 < g w
        ==> (\w. lift(max (rh_bose_measure_kernel t (sqrt(g w))) (&0)))
            continuous (at w)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\w. lift(max (rh_bose_measure_kernel t (sqrt((g:real^N->real) w))) (&0))) =
    lift o ((\r. max (rh_bose_measure_kernel t (sqrt r)) (&0)) o g)`
  SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  ASM_SMT_TAC[REAL_CONTINUOUS_CONTINUOUS1; REAL_CONTINUOUS_AT_COMPOSE;
    REAL_CONTINUOUS_ATREAL_WITHINREAL; RH_BOSE_PROJ_KERNEL_SQRT_CONTINUOUS]);;

let RH_BOSE_PROJ_MEASURABLE_PUNCTURED = prove
 (`!f:real^N->real^M.
        (!x. ~(x = vec 0) ==> f continuous (at x)) ==> f measurable_on (:real^N)`,
  ASM_SMT_TAC[CONTINUOUS_AE_IMP_MEASURABLE_ON_LEBESGUE_MEASURABLE_SUBSET; NEGLIGIBLE_SING;
    LEBESGUE_MEASURABLE_UNIV; CONTINUOUS_AT_IMP_CONTINUOUS_ON]);;

let RH_BOSE_PROJ_INV_SQ_LINE = prove
 (`(\z:real^1. lift(inv((&1 + abs(drop z)) pow 2)))
   absolutely_integrable_on (:real^1)`,
  MP_TAC(ISPECL [`\z:real. inv(&1 + z)`; `\z:real. inv((&1 + z) pow 2)`; `&0`]
         RH_BOSE_PROJ_IMPROPER_FTC_VEC) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [X_GEN_TAC `z:real` THEN DISCH_TAC THEN REAL_DIFF_TAC THEN
      ASM_SMT_TAC[];
      ASM_SMT_TAC[REAL_LE_INV; REAL_POW_LE];
      REWRITE_TAC[REALLIM_AT_POSINFINITY] THEN
      X_GEN_TAC `e:real` THEN DISCH_TAC THEN EXISTS_TAC `inv e` THEN
      ASM_SMT_TAC[REAL_LT_INV_EQ; REAL_ABS_INV; REAL_INV_INV;
        REAL_LT_INV2]];
    DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
  SUBGOAL_THEN
   `(\x:real^1. if &0 <= drop x then lift(inv((&1 + drop x) pow 2)) else vec 0) =
    (\x. if x IN {x | &0 <= drop x}
         then lift(inv((&1 + abs(drop x)) pow 2)) else vec 0)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ABSOLUTELY_INTEGRABLE_RESTRICT_UNIV] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(\z:real^1. lift(inv((&1 + abs(drop z)) pow 2)))
    absolutely_integrable_on IMAGE (--) {x | &0 <= drop x}`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM ABSOLUTELY_INTEGRABLE_REFLECT_GEN; DROP_NEG; REAL_ABS_NEG];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(:real^1) = {x | &0 <= drop x} UNION IMAGE (--) {x | &0 <= drop x}`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[IN_IMAGE; VECTOR_NEG_NEG;
      DROP_NEG];
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_UNION THEN ASM_REWRITE_TAC[]]);;

let RH_BOSE_PROJ_KERNEL_DOMINATE = prove
 (`!t d s z. &0 < t /\ &0 < d /\ d <= &1 /\ d <= s
             ==> abs(max (rh_bose_measure_kernel t (sqrt(s + z pow 2))) (&0)) <=
                 &2 / (pi * d pow 2) * inv((&1 + abs z) pow 2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < s + z pow 2` ASSUME_TAC THENL
   [MP_TAC(SPEC `z:real` REAL_LE_POW_2) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `r = sqrt(s + z pow 2)` THEN
  SUBGOAL_THEN `&0 < r /\ r pow 2 = s + z pow 2` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN ASM_SIMP_TAC[SQRT_POS_LT; SQRT_POW_2; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  MP_TAC(SPECL [`t:real`; `r:real`] RH_BOSE_MEASURE_KERNEL_LE) THEN
  MP_TAC(SPECL [`t:real`; `r:real`] RH_BOSE_MEASURE_KERNEL_NONNEG) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
  ABBREV_TAC `k = rh_bose_measure_kernel t r` THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `abs(max k (&0)) = k` SUBST1_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `&1 / (pi * r pow 4)` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `r pow 4 = (s + z pow 2) pow 2` SUBST1_TAC THENL
   [ASM_SMT_TAC[REAL_POW_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `(&1 + abs z) pow 2 <= &2 * (&1 + z pow 2)` ASSUME_TAC THENL
   [MP_TAC(SPEC `&1 - abs z` REAL_LE_POW_2) THEN
    MP_TAC(SPEC `z:real` REAL_POW2_ABS) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `d pow 2 * (&1 + z pow 2) <= (d + z pow 2) pow 2` ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 <= z pow 2 * (d * (&2 - d) + z pow 2)` MP_TAC THENL
     [ASM_SMT_TAC[REAL_LE_MUL; REAL_LE_POW_2];
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(d + z pow 2) pow 2 <= (s + z pow 2) pow 2` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_POW_LE2; REAL_LE_POW_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (&1 + abs z) pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < d pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `&2 / (pi * d pow 2) * inv((&1 + abs z) pow 2) =
    &1 / (pi * (d pow 2 * (&1 + abs z) pow 2 / &2))`
  SUBST1_TAC THENL
   [MP_TAC PI_POS THEN UNDISCH_TAC `&0 < d pow 2` THEN
    UNDISCH_TAC `&0 < (&1 + abs z) pow 2` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[real_div; REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LT_MUL; PI_POS];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
   [MP_TAC PI_POS THEN REAL_ARITH_TAC; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `d pow 2 * (&1 + z pow 2)` THEN
  ASM_SMT_TAC[REAL_LE_LMUL]);;

let RH_BOSE_PROJ_SECTION_INTEGRABLE = prove
 (`!t s. &0 < t /\ &0 < s
         ==> (\z:real^1. lift(max (rh_bose_measure_kernel t
                                     (sqrt(s + drop z pow 2))) (&0)))
             absolutely_integrable_on (:real^1)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_ABSOLUTELY_INTEGRABLE THEN
  EXISTS_TAC `\z:real^1. (&2 / (pi * min s (&1) pow 2)) %
                         lift(inv((&1 + abs(drop z)) pow 2))` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_IMP_MEASURABLE_ON THEN
    MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON THEN
    X_GEN_TAC `z:real^1` THEN DISCH_TAC THEN
    MATCH_MP_TAC RH_BOSE_PROJ_KERNEL_COMPOSE_CONTINUOUS THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[REAL_CONTINUOUS_ADD; REAL_CONTINUOUS_CONST; REAL_CONTINUOUS_POW; drop;
        REAL_CONTINUOUS_AT_COMPONENT; DIMINDEX_1; LE_REFL];
      MP_TAC(SPEC `drop z` REAL_LE_POW_2) THEN ASM_REAL_ARITH_TAC];
    ASM_SMT_TAC[ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE; ABSOLUTELY_INTEGRABLE_CMUL;
      RH_BOSE_PROJ_INV_SQ_LINE];
    ASM_SMT_TAC[NORM_LIFT; DROP_CMUL; LIFT_DROP; RH_BOSE_PROJ_KERNEL_DOMINATE]]);;

let RH_BOSE_PROJ_DENSITY_INTEGRAL = prove
 (`!t p:real^2.
        &0 < t /\ ~(p = vec 0)
        ==> (\z:real^1. lift(max (rh_bose_measure_kernel t
                                    (sqrt(norm p pow 2 + drop z pow 2))) (&0)))
            absolutely_integrable_on (:real^1) /\
            lift(rh_bose_measure_density t p) =
            integral (:real^1)
              (\z. lift(max (rh_bose_measure_kernel t
                               (sqrt(norm p pow 2 + drop z pow 2))) (&0)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`t:real`; `norm(p:real^2) pow 2`]
         RH_BOSE_PROJ_SECTION_INTEGRABLE) THEN
  ASM_SIMP_TAC[REAL_POW_LT; NORM_POS_LT; ABSOLUTELY_REAL_INTEGRABLE_ON; IMAGE_LIFT_UNIV;
    o_DEF; rh_bose_measure_density; REAL_INTEGRAL;
    ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE; LIFT_DROP]);;

let RH_BOSE_PROJ_DENSITY_CONTINUOUS = prove
 (`!t p:real^2.
        &0 < t /\ ~(p = vec 0)
        ==> (\p. lift(rh_bose_measure_density t p)) continuous (at p)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CONTINUOUS_AT_SEQUENTIALLY] THEN
  X_GEN_TAC `x:num->real^2` THEN DISCH_TAC THEN REWRITE_TAC[o_DEF] THEN
  SUBGOAL_THEN `&0 < norm(p:real^2)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[NORM_POS_LT]; ALL_TAC] THEN
  ABBREV_TAC `d = min ((norm(p:real^2) / &2) pow 2) (&1)` THEN
  SUBGOAL_THEN `&0 < d /\ d <= &1 /\ d <= (norm(p:real^2) / &2) pow 2`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_POW_LT];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LIM_SEQUENTIALLY]) THEN
  DISCH_THEN(MP_TAC o SPEC `norm(p:real^2) / &2`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  SUBGOAL_THEN
   `!i. ~((x:num->real^2)(i + N) = vec 0) /\ d <= norm(x(i + N)) pow 2`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i + N:num`) THEN
    REWRITE_TAC[LE_ADDR] THEN DISCH_TAC THEN
    SUBGOAL_THEN `norm(p:real^2) / &2 < norm((x:num->real^2)(i + N))`
    ASSUME_TAC THENL
     [UNDISCH_TAC `dist((x:num->real^2)(i + N),p) < norm(p:real^2) / &2` THEN
      NORM_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SMT_TAC[NORM_POS_LT; REAL_LE_TRANS; REAL_POW_LE2];
    ALL_TAC] THEN
  MATCH_MP_TAC SEQ_OFFSET_REV THEN EXISTS_TAC `N:num` THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!i. lift(rh_bose_measure_density t ((x:num->real^2)(i + N))) =
        integral (:real^1)
          (\z. lift(max (rh_bose_measure_kernel t
                           (sqrt(norm(x(i + N)) pow 2 + drop z pow 2))) (&0)))`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SMT_TAC[RH_BOSE_PROJ_DENSITY_INTEGRAL];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL RH_BOSE_PROJ_DENSITY_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`\i z:real^1. lift(max (rh_bose_measure_kernel t
                    (sqrt(norm((x:num->real^2)(i + N)) pow 2 + drop z pow 2))) (&0))`;
    `\z:real^1. lift(max (rh_bose_measure_kernel t
                    (sqrt(norm(p:real^2) pow 2 + drop z pow 2))) (&0))`;
    `\z:real^1. lift(&2 / (pi * d pow 2) * inv((&1 + abs(drop z)) pow 2))`;
    `(:real^1)`] DOMINATED_CONVERGENCE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE; RH_BOSE_PROJ_SECTION_INTEGRABLE];
    REWRITE_TAC[LIFT_CMUL] THEN ASM_SMT_TAC[INTEGRABLE_CMUL;
      ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE; RH_BOSE_PROJ_INV_SQ_LINE];
    ASM_SMT_TAC[NORM_LIFT; LIFT_DROP; RH_BOSE_PROJ_KERNEL_DOMINATE];
    X_GEN_TAC `z:real^1` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`t:real`; `\w:real^2. norm w pow 2 + drop z pow 2`; `p:real^2`]
           RH_BOSE_PROJ_KERNEL_COMPOSE_CONTINUOUS) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_CONTINUOUS_ADD THEN REWRITE_TAC[REAL_CONTINUOUS_CONST] THEN
        MATCH_MP_TAC REAL_CONTINUOUS_POW THEN REWRITE_TAC[REAL_CONTINUOUS_NORM_AT];
        ASM_SMT_TAC[REAL_LE_POW_2]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[CONTINUOUS_AT_SEQUENTIALLY; SEQ_OFFSET; o_DEF]]);;

let RH_BOSE_PROJ_DENSITY_MEASURABLE = prove
 (`!t. &0 < t ==> (\p:real^2. lift(rh_bose_measure_density t p))
                  measurable_on (:real^2)`,
  ASM_SMT_TAC[RH_BOSE_PROJ_MEASURABLE_PUNCTURED; RH_BOSE_PROJ_DENSITY_CONTINUOUS]);;

let RH_BOSE_PROJ_SHELL_FTC = prove
 (`!t x. &0 < t /\ ~(x = &0)
         ==> (\r:real^1. if &0 <= drop r
                         then lift(&2 * pi * drop r *
                                   max (rh_bose_measure_kernel t
                                          (sqrt(x pow 2 + drop r pow 2))) (&0))
                         else vec 0) integrable_on (:real^1) /\
             integral (:real^1)
               (\r. if &0 <= drop r
                    then lift(&2 * pi * drop r *
                              max (rh_bose_measure_kernel t
                                     (sqrt(x pow 2 + drop r pow 2))) (&0))
                    else vec 0) =
             lift(rh_bose_measure_axis t (abs x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < x pow 2` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_POW_2; REAL_LT_SQUARE]; ALL_TAC] THEN
  SUBGOAL_THEN `!r. &0 < x pow 2 + r pow 2` ASSUME_TAC THENL
   [GEN_TAC THEN MP_TAC(SPEC `r:real` REAL_LE_POW_2) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!r. max (rh_bose_measure_kernel t (sqrt(x pow 2 + r pow 2))) (&0) =
        rh_bose_measure_kernel t (sqrt(x pow 2 + r pow 2))`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SMT_TAC[RH_BOSE_MEASURE_KERNEL_NONNEG; SQRT_POS_LE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\r. rh_bose_measure_axis t (sqrt(x pow 2 + r pow 2))`;
    `\r. &2 * pi * r * rh_bose_measure_kernel t (sqrt(x pow 2 + r pow 2))`;
    `&0`] RH_BOSE_PROJ_IMPROPER_FTC_VEC) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [X_GEN_TAC `r:real` THEN DISCH_TAC THEN
      ABBREV_TAC `S = sqrt(x pow 2 + r pow 2)` THEN
      SUBGOAL_THEN `&0 < S` ASSUME_TAC THENL
       [EXPAND_TAC "S" THEN ASM_SIMP_TAC[SQRT_POS_LT]; ALL_TAC] THEN
      SUBGOAL_THEN
       `((\r. sqrt(x pow 2 + r pow 2)) has_real_derivative
         (inv(&2 * S) * (&2 * r))) (atreal r)`
      ASSUME_TAC THENL
       [EXPAND_TAC "S" THEN REAL_DIFF_TAC THEN
        ASM_SMT_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`\r. sqrt(x pow 2 + r pow 2)`;
                     `\s. --(rh_bose_measure_axis t s)`;
                     `inv(&2 * S) * (&2 * r)`;
                     `&2 * pi * S * rh_bose_measure_kernel t S`; `r:real`]
             REAL_DIFF_CHAIN_ATREAL) THEN
      ASM_SIMP_TAC[o_DEF; RH_BOSE_MEASURE_HAS_DERIV_AT_NEG_AXIS] THEN
      MATCH_MP_TAC(TAUT `(a <=> b) ==> a ==> b`) THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      UNDISCH_TAC `&0 < S` THEN CONV_TAC REAL_FIELD;
      ASM_SMT_TAC[REAL_LE_MUL; PI_POS_LE; RH_BOSE_MEASURE_KERNEL_NONNEG;
        SQRT_POS_LE];
      REWRITE_TAC[REALLIM_AT_POSINFINITY] THEN
      X_GEN_TAC `e:real` THEN DISCH_TAC THEN
      MP_TAC(SPEC `t:real` RH_BOSE_MEASURE_TENDSTO_AXIS) THEN
      ASM_REWRITE_TAC[REALLIM_AT_POSINFINITY] THEN
      DISCH_THEN(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_TAC `b:real`) THEN
      EXISTS_TAC `abs b` THEN X_GEN_TAC `r:real` THEN DISCH_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      MATCH_MP_TAC(REAL_ARITH `b <= r /\ r <= s ==> s >= b`) THEN
      ASM_SMT_TAC[REAL_LE_RSQRT]];
    ALL_TAC] THEN
  SIMP_TAC[REAL_ARITH `&0 pow 2 = &0`; REAL_ADD_RID; POW_2_SQRT_ABS;
    ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE]);;

let RH_BOSE_PROJ_SHELL_PLANE = prove
 (`!t x. &0 < t /\ ~(x = &0)
         ==> (\w:real^2. lift(max (rh_bose_measure_kernel t
                                     (sqrt(x pow 2 + norm w pow 2))) (&0)))
             absolutely_integrable_on (:real^2) /\
             integral (:real^2)
               (\w. lift(max (rh_bose_measure_kernel t
                                (sqrt(x pow 2 + norm w pow 2))) (&0))) =
             lift(rh_bose_measure_axis t (abs x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC
   `\r. max (rh_bose_measure_kernel t (sqrt(x pow 2 + r pow 2))) (&0)`
   RH_BOSE_PROJ_RADIAL_PLANE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_IMP_MEASURABLE_ON THEN
    MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON THEN
    X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
    MATCH_MP_TAC RH_BOSE_PROJ_KERNEL_COMPOSE_CONTINUOUS THEN
    ASM_SMT_TAC[REAL_CONTINUOUS_ADD; REAL_CONTINUOUS_CONST; REAL_CONTINUOUS_POW;
      REAL_CONTINUOUS_NORM_AT; REAL_LT_SQUARE];
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_BOSE_PROJ_SHELL_FTC]);;

let RH_BOSE_PROJ_MARGINAL = prove
 (`!t x. &0 < t /\ ~(x = &0)
         ==> (\y:real^1. lift(rh_bose_measure_density t (vector[x; drop y])))
             absolutely_integrable_on (:real^1) /\
             integral (:real^1)
               (\y. lift(rh_bose_measure_density t (vector[x; drop y]))) =
             lift(rh_bose_measure_axis t (abs x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_BOSE_PROJ_SHELL_PLANE) THEN
  ASM_REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[RH_BOSE_PROJ_TWIZZLE] THEN REWRITE_TAC[] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP FUBINI_ABSOLUTELY_INTEGRABLE) THEN
  ASM_REWRITE_TAC[RH_BOSE_PROJ_LAMBDA_PASTECART; RH_BOSE_PROJ_NORM_VECTOR_POW] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `!y:real^1.
      integral (:real^1)
        (\z. lift(max (rh_bose_measure_kernel t
                         (sqrt(x pow 2 + drop y pow 2 + drop z pow 2))) (&0))) =
      lift(rh_bose_measure_density t (vector[x; drop y]))`
  (fun th -> REWRITE_TAC[th]) THENL
   [X_GEN_TAC `y:real^1` THEN
    MP_TAC(SPECL [`t:real`; `vector[x; drop y]:real^2`]
           RH_BOSE_PROJ_DENSITY_INTEGRAL) THEN
    REWRITE_TAC[RH_BOSE_PROJ_NORM_VECTOR_POW; GSYM REAL_ADD_ASSOC] THEN
    ASM_SMT_TAC[VECTOR_2; VEC_COMPONENT];
    ALL_TAC] THEN
  ASM_SMT_TAC[NONNEGATIVE_ABSOLUTELY_INTEGRABLE; DIMINDEX_1; drop; LIFT_DROP;
    RH_BOSE_PROJ_DENSITY_NONNEG; integrable_on; INTEGRAL_UNIQUE]);;

let RH_BOSE_PROJ_AXIS_CONTINUOUS = prove
 (`!t y. &0 < t /\ ~(y = &0)
         ==> rh_bose_measure_axis t real_continuous (atreal y)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_DIFFERENTIABLE_IMP_CONTINUOUS_ATREAL THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM ETA_AX] THEN
  REWRITE_TAC[rh_bose_measure_axis] THEN REAL_DIFFERENTIABLE_TAC THEN
  REWRITE_TAC[REAL_ENTIRE; REAL_POW_EQ_0; DE_MORGAN_THM] THEN
  ASM_SMT_TAC[REAL_EXP_INJ; real_div; REAL_ENTIRE; REAL_INV_EQ_0]);;

let RH_BOSE_PROJ_AXIS_F_MEASURABLE = prove
 (`!t f. &0 < t /\ f real_measurable_on (:real)
         ==> (\x:real^1. lift(rh_bose_measure_axis t (drop x) * f(drop x)))
             measurable_on (:real^1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\x:real^1. lift(rh_bose_measure_axis t (drop x))`;
                 `\x:real^1. lift(f(drop x))`; `(:real^1)`]
         MEASURABLE_ON_DROP_MUL) THEN
  REWRITE_TAC[LIFT_DROP; GSYM LIFT_CMUL] THEN DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_BOSE_PROJ_MEASURABLE_PUNCTURED THEN
    X_GEN_TAC `x:real^1` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`t:real`; `drop x`] RH_BOSE_PROJ_AXIS_CONTINUOUS) THEN
    ASM_SIMP_TAC[DROP_EQ_0; REAL_CONTINUOUS_CONTINUOUS_ATREAL; LIFT_DROP; o_DEF];
    UNDISCH_TAC `f real_measurable_on (:real)` THEN
    REWRITE_TAC[real_measurable_on; IMAGE_LIFT_UNIV; o_DEF]]);;

let RH_BOSE_PROJ_ORTHOGONAL_CHANGE = prove
 (`!(FF:real^2->real^1) g.
        orthogonal_transformation g
        ==> ((\w. FF(g w)) absolutely_integrable_on (:real^2) <=>
             FF absolutely_integrable_on (:real^2)) /\
            (FF absolutely_integrable_on (:real^2)
             ==> integral (:real^2) (\w. FF(g w)) = integral (:real^2) FF)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `abs(det(matrix(g:real^2->real^2))) = &1` ASSUME_TAC THENL
   [ASM_SMT_TAC[ORTHOGONAL_TRANSFORMATION_MATRIX; DET_ORTHOGONAL_MATRIX];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (g:real^2->real^2) (:real^2) = (:real^2)` ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV] THEN
    ASM_MESON_TAC[ORTHOGONAL_TRANSFORMATION_SURJECTIVE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`FF:real^2->real^1`; `g:real^2->real^2`; `(:real^2)`]
         HAS_ABSOLUTE_INTEGRAL_CHANGE_OF_VARIABLES_LINEAR) THEN
  ASM_REWRITE_TAC[VECTOR_MUL_LID] THEN ASM_SMT_TAC[ORTHOGONAL_TRANSFORMATION]);;

let RH_BOSE_PROJ_ROTATION = prove
 (`!u:real^2.
        norm u = &1
        ==> orthogonal_transformation
              (\w:real^2. w$1 % u + w$2 % vector[--(u$2); u$1]) /\
            (!w:real^2. u dot (w$1 % u + w$2 % vector[--(u$2); u$1]) = w$1)`,
  GEN_TAC THEN REWRITE_TAC[NORM_EQ_1; DOT_2] THEN DISCH_TAC THEN
  REWRITE_TAC[ORTHOGONAL_TRANSFORMATION] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[linear; CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_ADD_COMPONENT;
                VECTOR_MUL_COMPONENT; VECTOR_2] THEN
    REPEAT STRIP_TAC THEN CONV_TAC REAL_RING;
    GEN_TAC THEN REWRITE_TAC[NORM_EQ; DOT_2; VECTOR_ADD_COMPONENT;
                             VECTOR_MUL_COMPONENT; VECTOR_2] THEN
    POP_ASSUM MP_TAC THEN CONV_TAC REAL_RING;
    GEN_TAC THEN REWRITE_TAC[VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
                             VECTOR_2] THEN
    POP_ASSUM MP_TAC THEN CONV_TAC REAL_RING]);;

let RH_BOSE_PROJ_DENSITY_NORM = prove
 (`!t p q:real^2. norm p = norm q
                  ==> rh_bose_measure_density t p = rh_bose_measure_density t q`,
  SIMP_TAC[rh_bose_measure_density]);;

let RH_BOSE_PROJ_LAMBDA_COMPONENTS = prove
 (`!p:real^(1,1)finite_sum.
        ((lambda i. p$i):real^2)$1 = drop(fstcart p) /\
        ((lambda i. p$i):real^2)$2 = drop(sndcart p)`,
  MATCH_ACCEPT_TAC RH_RADIAL_LAMBDA_COMPONENTS);;

let RH_BOSE_PROJ_FUBINI = prove
 (`!t f. &0 < t /\ f real_measurable_on (:real)
         ==> ((\w:real^2. lift(rh_bose_measure_density t w * f(w$1)))
              absolutely_integrable_on (:real^2) <=>
              (\x:real^1. lift(rh_bose_measure_axis t (drop x) * f(drop x)))
              absolutely_integrable_on (:real^1)) /\
             ((\w:real^2. lift(rh_bose_measure_density t w * f(w$1)))
              absolutely_integrable_on (:real^2)
              ==> integral (:real^2)
                    (\w. lift(rh_bose_measure_density t w * f(w$1))) =
                  integral (:real^1)
                    (\x. lift(rh_bose_measure_axis t (drop x) * f(drop x))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ONCE_REWRITE_TAC[RH_BOSE_PROJ_TWIZZLE] THEN
  REWRITE_TAC[RH_BOSE_PROJ_LAMBDA_COMPONENTS] THEN
  ABBREV_TAC `G = \p:real^(1,1)finite_sum.
                    lift(rh_bose_measure_density t ((lambda i. p$i):real^2) *
                         f(drop(fstcart p)))` THEN
  SUBGOAL_THEN
   `(G:real^(1,1)finite_sum->real^1) measurable_on (:real^(1,1)finite_sum)`
  ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN
    MP_TAC(ISPECL
     [`\p:real^(1,1)finite_sum.
         lift(rh_bose_measure_density t ((lambda i. p$i):real^2))`;
      `\p:real^(1,1)finite_sum. lift(f(drop(fstcart p)))`;
      `(:real^(1,1)finite_sum)`] MEASURABLE_ON_DROP_MUL) THEN
    REWRITE_TAC[LIFT_DROP; GSYM LIFT_CMUL] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`\x:real^(1,1)finite_sum. (lambda i. x$i):real^2`;
                     `\w:real^2. lift(rh_bose_measure_density t w)`;
                     `(:real^(1,1)finite_sum)`]
             MEASURABLE_ON_LINEAR_IMAGE_EQ_GEN) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[DIMINDEX_2; DIMINDEX_FINITE_SUM; DIMINDEX_1; linear; CART_EQ;
          LAMBDA_BETA; ARITH; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `IMAGE (\x:real^(1,1)finite_sum. (lambda i. x$i):real^2) UNIV = UNIV`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV] THEN X_GEN_TAC `z:real^2` THEN
        EXISTS_TAC `(lambda i. (z:real^2)$i):real^(1,1)finite_sum` THEN
        SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_FINITE_SUM; DIMINDEX_2;
                 DIMINDEX_1; ARITH];
        ALL_TAC] THEN
      ASM_SIMP_TAC[RH_BOSE_PROJ_DENSITY_MEASURABLE; o_DEF];
      MP_TAC(ISPEC `\x:real^1. lift(f(drop x))`
        (INST_TYPE [`:1`,`:N`] MEASURABLE_ON_COMPOSE_FSTCART)) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      UNDISCH_TAC `f real_measurable_on (:real)` THEN
      REWRITE_TAC[real_measurable_on; IMAGE_LIFT_UNIV; o_DEF]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:real^1.
      ~(x = vec 0)
      ==> (\y:real^1. (G:real^(1,1)finite_sum->real^1) (pastecart x y))
          absolutely_integrable_on (:real^1) /\
          integral (:real^1) (\y. G(pastecart x y)) =
          lift(rh_bose_measure_axis t (drop x) * f(drop x)) /\
          integral (:real^1) (\y. lift(norm(G(pastecart x y)))) =
          lift(norm(lift(rh_bose_measure_axis t (drop x) * f(drop x))))`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:real^1` THEN DISCH_TAC THEN EXPAND_TAC "G" THEN
    REWRITE_TAC[RH_BOSE_PROJ_LAMBDA_PASTECART; FSTCART_PASTECART] THEN
    MP_TAC(SPECL [`t:real`; `drop x`] RH_BOSE_PROJ_MARGINAL) THEN
    ASM_REWRITE_TAC[DROP_EQ_0; RH_BOSE_PROJ_AXIS_ABS] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!y:real^1.
        lift(rh_bose_measure_density t (vector[drop x; drop y]) * f(drop x)) =
        f(drop x) % lift(rh_bose_measure_density t (vector[drop x; drop y]))`
    (fun th -> REWRITE_TAC[th]) THENL
     [ASM_SMT_TAC[LIFT_CMUL];
      ALL_TAC] THEN
    REWRITE_TAC[NORM_MUL; NORM_LIFT] THEN
    SUBGOAL_THEN
     `!y:real^1.
        lift(abs(f(drop x)) *
             abs(rh_bose_measure_density t (vector[drop x; drop y]))) =
        abs(f(drop x)) % lift(rh_bose_measure_density t (vector[drop x; drop y]))`
    (fun th -> REWRITE_TAC[th]) THENL
     [ASM_SMT_TAC[LIFT_CMUL; RH_BOSE_PROJ_DENSITY_NONNEG];
      ALL_TAC] THEN
    ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_CMUL; INTEGRAL_CMUL;
                 ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE] THEN
    ASM_SMT_TAC[LIFT_CMUL; REAL_ABS_MUL; RH_BOSE_PROJ_AXIS_NONNEG];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(G:real^(1,1)finite_sum->real^1) absolutely_integrable_on
    (:real^(1,1)finite_sum) <=>
    (\x:real^1. lift(rh_bose_measure_axis t (drop x) * f(drop x)))
    absolutely_integrable_on (:real^1)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP FUBINI_TONELLI th]) THEN
    TRANS_TAC EQ_TRANS `(\x:real^1. lift(norm(lift(rh_bose_measure_axis t (drop x) * f(drop
      x))))) integrable_on (:real^1)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(TAUT `a /\ (b <=> c) ==> (a /\ b <=> c)`) THEN CONJ_TAC THENL
       [MATCH_MP_TAC NEGLIGIBLE_SUBSET THEN EXISTS_TAC `{vec 0:real^1}` THEN
        REWRITE_TAC[NEGLIGIBLE_SING; SUBSET; IN_ELIM_THM; IN_SING] THEN
        ASM_SMT_TAC[];
        ASM_SMT_TAC[INTEGRABLE_SPIKE_EQ; NEGLIGIBLE_SING]];
      ASM_SMT_TAC[ABSOLUTELY_INTEGRABLE_MEASURABLE; RH_BOSE_PROJ_AXIS_F_MEASURABLE]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(G:real^(1,1)finite_sum->real^1) absolutely_integrable_on
    (:real^(1,1)finite_sum)`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP FUBINI_INTEGRAL) THEN
  MATCH_MP_TAC INTEGRAL_SPIKE THEN EXISTS_TAC `{vec 0:real^1}` THEN
  ASM_SIMP_TAC[NEGLIGIBLE_SING; IN_DIFF; IN_SING]);;

let RH_BOSE_PROJ_CORE = prove
 (`!t (u:real^2) f.
        &0 < t /\ norm u = &1 /\ f real_measurable_on (:real)
        ==> ((\p:real^2. lift(rh_bose_measure_density t p * f(u dot p)))
             absolutely_integrable_on (:real^2) <=>
             (\x:real^1. lift(rh_bose_measure_axis t (drop x) * f(drop x)))
             absolutely_integrable_on (:real^1)) /\
            ((\p:real^2. lift(rh_bose_measure_density t p * f(u dot p)))
             absolutely_integrable_on (:real^2)
             ==> integral (:real^2)
                   (\p. lift(rh_bose_measure_density t p * f(u dot p))) =
                 integral (:real^1)
                   (\x. lift(rh_bose_measure_axis t (drop x) * f(drop x))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\p:real^2. lift(rh_bose_measure_density t p * f(u dot p))`;
    `\w:real^2. w$1 % u + w$2 % vector[--((u:real^2)$2); u$1]`]
   RH_BOSE_PROJ_ORTHOGONAL_CHANGE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RH_BOSE_PROJ_ROTATION]; ALL_TAC] THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(\w:real^2. lift(rh_bose_measure_density t
                       (w$1 % u + w$2 % vector[--((u:real^2)$2); u$1]) *
                     f(u dot (w$1 % u + w$2 % vector[--(u$2); u$1])))) =
    (\w. lift(rh_bose_measure_density t w * f(w$1)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `w:real^2` THEN
    MP_TAC(SPEC `u:real^2` RH_BOSE_PROJ_ROTATION) THEN
    ASM_SMT_TAC[ORTHOGONAL_TRANSFORMATION; RH_BOSE_PROJ_DENSITY_NORM];
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_BOSE_PROJ_FUBINI]);;

let RH_BOSE_MEASURE_PROJECTION = prove
 (`!t (u:real^2) (f:real->real).
        &0 < t /\ norm u = &1 /\ f real_measurable_on (:real)
        ==> (rh_bose_integrable t (\P. f(u dot P)) <=>
             (\x. rh_bose_measure_axis t (abs x) * f x)
             absolutely_real_integrable_on (:real)) /\
            rh_bose_integral t (\P. f(u dot P)) =
            (if (\x. rh_bose_measure_axis t (abs x) * f x)
                absolutely_real_integrable_on (:real)
             then real_integral (:real)
                    (\x. rh_bose_measure_axis t (abs x) * f x)
             else &0)`,
  ASM_SIMP_TAC[RH_BOSE_PROJ_AXIS_ABS; RH_BOSE_MEASURE_BOSE_DEF; RH_BOSE_PROJ_CORE;
    ABSOLUTELY_REAL_INTEGRABLE_ON; IMAGE_LIFT_UNIV; o_DEF;
    ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE; REAL_INTEGRAL]);;

let RH_BOSE_MEASURE_MASS = prove
 (`!t (u:real^2) a.
        &0 < t /\ norm u = &1 /\ &0 < a
        ==> rh_bose_integrable t (\P. if a < u dot P then &1 else &0) /\
            rh_bose_integral t (\P. if a < u dot P then &1 else &0) =
            rh_bose_measure_tail t a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`t:real`; `u:real^2`; `\x:real. if a < x then &1 else &0`]
         RH_BOSE_MEASURE_PROJECTION) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `{x:real | x > a}` REAL_LEBESGUE_MEASURABLE_OPEN) THEN
    REWRITE_TAC[REAL_OPEN_HALFSPACE_GT; real_lebesgue_measurable; IN_ELIM_THM;
                real_gt];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rh_bose_measure_tail t`; `rh_bose_measure_axis t`; `a:real`]
         RH_BOSE_PROJ_IMPROPER_FTC_VEC) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_MEASURE_HAS_DERIV_AT_NEG_TAIL; RH_BOSE_PROJ_AXIS_NONNEG;
     RH_BOSE_MEASURE_TENDSTO_TAIL];
    ALL_TAC] THEN
  STRIP_TAC THEN REWRITE_TAC[RH_BOSE_PROJ_AXIS_ABS] THEN
  SUBGOAL_THEN
   `!x:real^1. ~(x = lift a)
               ==> lift(rh_bose_measure_axis t (drop x) *
                        (if a < drop x then &1 else &0)) =
                   (if a <= drop x then lift(rh_bose_measure_axis t (drop x))
                    else vec 0)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[LIFT_DROP; LIFT_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x:real^1. lift(rh_bose_measure_axis t (drop x) *
                     (if a < drop x then &1 else &0)))
    absolutely_integrable_on (:real^1)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ABSOLUTELY_INTEGRABLE_SPIKE; NEGLIGIBLE_SING];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_INTEGRAL; ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE;
               IMAGE_LIFT_UNIV; o_DEF; ABSOLUTELY_REAL_INTEGRABLE_ON] THEN
  DISCH_THEN(K ALL_TAC) THEN
  SUBGOAL_THEN
   `integral (:real^1)
      (\x. lift(rh_bose_measure_axis t (drop x) *
                (if a < drop x then &1 else &0))) =
    integral (:real^1)
      (\x. if a <= drop x then lift(rh_bose_measure_axis t (drop x)) else vec 0)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC INTEGRAL_SPIKE THEN EXISTS_TAC `{lift a}` THEN
    ASM_SIMP_TAC[NEGLIGIBLE_SING; IN_DIFF; IN_SING];
    ASM_REWRITE_TAC[LIFT_DROP]]);;

let RH_BOSE_PROJ_TAIL_BOUND = prove
 (`!t x. &0 < t /\ &0 < x
         ==> &0 <= rh_bose_measure_tail t x /\
             rh_bose_measure_tail t x * x <= &4 * t / x /\
             rh_bose_measure_tail t x <= inv x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[rh_bose_measure_tail] THEN
  ABBREV_TAC `y = x / t` THEN
  SUBGOAL_THEN `&0 < y /\ x = t * y` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[];
      UNDISCH_TAC `&0 < t` THEN CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `y <= exp y - &1 /\ y pow 2 / &4 <= exp y - &1`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(SPEC `y:real` REAL_EXP_LE_X) THEN REAL_ARITH_TAC;
      SUBGOAL_THEN `exp y = exp(y / &2) pow 2` SUBST1_TAC THENL
       [REWRITE_TAC[GSYM REAL_EXP_N] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
        ALL_TAC] THEN
      MP_TAC(SPEC `y / &2` REAL_EXP_LE_X) THEN DISCH_TAC THEN
      SUBGOAL_THEN `(&1 + y / &2) pow 2 <= exp(y / &2) pow 2` MP_TAC THENL
       [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      UNDISCH_TAC `&0 < y` THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `D = exp y - &1` THEN
  SUBGOAL_THEN `&0 < D` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LE_DIV];
    SUBGOAL_THEN `&1 / D / t * t * y = y / D /\ &4 * t / (t * y) = &4 / y`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [MAP_EVERY UNDISCH_TAC [`&0 < D`; `&0 < t`; `&0 < y`] THEN
      CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    ASM_SMT_TAC[REAL_LE_LDIV_EQ; REAL_LE_RDIV_EQ];
    SUBGOAL_THEN `&1 / D / t = inv(t * D)` SUBST1_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`&0 < D`; `&0 < t`] THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    ASM_SMT_TAC[REAL_LE_INV2; REAL_LE_LMUL]]);;

let RH_BOSE_PROJ_TAIL_MUL_LIM = prove
 (`!t b. &0 < t
         ==> ((\x. rh_bose_measure_tail t x * (x - b)) ---> &0) at_posinfinity`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REALLIM_AT_POSINFINITY; REAL_SUB_RZERO] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  EXISTS_TAC `&1 + (&4 * t + abs b) / e` THEN X_GEN_TAC `x:real` THEN
  DISCH_TAC THEN
  MP_TAC(SPEC_ALL RH_BOSE_PROJ_TAIL_BOUND) THEN
  ASM_SIMP_TAC[] THEN
  ABBREV_TAC `tl = rh_bose_measure_tail t x` THEN STRIP_TAC THEN
  TRANS_TAC REAL_LET_TRANS `(&4 * t + abs b) / x` THEN
  CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `tl * x + tl * abs b` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[REAL_ABS_MUL; REAL_ADD_LDISTRIB; REAL_LE_LMUL; REAL_LE_DIV];
      ALL_TAC] THEN
    ASM_SMT_TAC[real_div; REAL_ADD_RDISTRIB; REAL_LE_ADD2; REAL_LE_RMUL; REAL_LE_DIV];
    ASM_SMT_TAC[REAL_LT_LDIV_EQ; REAL_LE_DIV]]);;

let RH_BOSE_PROJ_HINGE_FTC = prove
 (`!t b. &0 < t /\ &0 < b
         ==> (\x:real^1. if b <= drop x
                         then lift(rh_bose_measure_axis t (drop x) * (drop x - b))
                         else vec 0) absolutely_integrable_on (:real^1) /\
             integral (:real^1)
               (\x. if b <= drop x
                    then lift(rh_bose_measure_axis t (drop x) * (drop x - b))
                    else vec 0) =
             lift(rh_bose_measure_potential t b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\x. rh_bose_measure_tail t x * (x - b) + rh_bose_measure_potential t x`;
    `\x. rh_bose_measure_axis t x * (x - b)`; `b:real`]
   RH_BOSE_PROJ_IMPROPER_FTC_VEC) THEN
  REWRITE_TAC[REAL_SUB_REFL; REAL_MUL_RZERO; REAL_ADD_LID] THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:real` THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`\x. --(rh_bose_measure_tail t x)`; `rh_bose_measure_axis t x`;
                   `\x:real. x - b`; `&1`; `x:real`]
           HAS_REAL_DERIVATIVE_MUL_ATREAL) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[RH_BOSE_MEASURE_HAS_DERIV_AT_NEG_TAIL] THEN
      REAL_DIFF_TAC THEN REAL_ARITH_TAC;
      DISCH_TAC] THEN
    MP_TAC(ISPECL
     [`\x. --(rh_bose_measure_tail t x) * (x - b)`;
      `--(rh_bose_measure_tail t x) * &1 + rh_bose_measure_axis t x * (x - b)`;
      `\x. --(rh_bose_measure_potential t x)`; `rh_bose_measure_tail t x`;
      `atreal x`] HAS_REAL_DERIVATIVE_ADD) THEN
    ASM_SMT_TAC[FUN_EQ_THM; RH_BOSE_MEASURE_HAS_DERIV_AT_NEG_POTENTIAL];
    ASM_SMT_TAC[REAL_LE_MUL; RH_BOSE_PROJ_AXIS_NONNEG];
    MP_TAC(ISPECL [`at_posinfinity`;
                   `\x. rh_bose_measure_tail t x * (x - b)`;
                   `rh_bose_measure_potential t`; `&0`; `&0`] REALLIM_ADD) THEN
    REWRITE_TAC[REAL_ADD_LID] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RH_BOSE_MEASURE_TENDSTO_POTENTIAL; RH_BOSE_PROJ_TAIL_MUL_LIM]]);;

let RH_BOSE_MEASURE_LINTEGRAL_HINGE = prove
 (`!t (u:real^2) a.
        &0 < t /\ &0 < a
        ==> rh_bose_integrable t (\P. max (u dot P - a) (&0)) /\
            rh_bose_integral t (\P. max (u dot P - a) (&0)) =
            norm u * rh_bose_measure_potential t (a / norm u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `u:real^2 = vec 0` THENL
   [ASM_REWRITE_TAC[DOT_LZERO; NORM_0; REAL_MUL_LZERO] THEN
    SUBGOAL_THEN `max (&0 - a) (&0) = &0` SUBST1_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[RH_BOSE_MEASURE_BOSE_DEF; REAL_MUL_RZERO; LIFT_NUM;
      ABSOLUTELY_INTEGRABLE_0; INTEGRAL_0; DROP_VEC];
    ALL_TAC] THEN
  ABBREV_TAC `n = norm(u:real^2)` THEN
  SUBGOAL_THEN `&0 < n` ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN ASM_REWRITE_TAC[NORM_POS_LT]; ALL_TAC] THEN
  ABBREV_TAC `e:real^2 = inv n % u` THEN
  SUBGOAL_THEN `norm(e:real^2) = &1` ASSUME_TAC THENL
   [ASM_SMT_TAC[NORM_MUL; REAL_ABS_INV; REAL_MUL_LINV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P:real^2. max (u dot P - a) (&0) = n * max (e dot P - a / n) (&0)`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN EXPAND_TAC "e" THEN REWRITE_TAC[DOT_LMUL] THEN
    ABBREV_TAC `y = (u:real^2) dot P` THEN
    SUBGOAL_THEN `y - a = n * (inv n * y - a / n)` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < n` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    ABBREV_TAC `z = inv n * y - a / n` THEN
    ASM_CASES_TAC `&0 <= z` THENL
     [SUBGOAL_THEN `&0 <= n * z` ASSUME_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_ARITH `&0 <= x ==> max x (&0) = x`];
      SUBGOAL_THEN `n * z <= &0` ASSUME_TAC THENL
       [MATCH_MP_TAC(REAL_ARITH `&0 <= n * --z ==> n * z <= &0`) THEN
        MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_ARITH `x <= &0 ==> max x (&0) = &0`;
                   REAL_ARITH `~(&0 <= z) ==> max z (&0) = &0`; REAL_MUL_RZERO]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`t:real`; `e:real^2`; `\x:real. n * max (x - a / n) (&0)`]
         RH_BOSE_MEASURE_PROJECTION) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_MEASURABLE_ON_LMUL THEN
    ASM_SIMP_TAC[REAL_MEASURABLE_ON_MAX; REAL_MEASURABLE_ON_CONST; REAL_MEASURABLE_ON_SUB;
      CONTINUOUS_IMP_REAL_MEASURABLE_ON; REAL_CONTINUOUS_ON_ID];
    ALL_TAC] THEN
  MP_TAC(SPECL [`t:real`; `a / n`] RH_BOSE_PROJ_HINGE_FTC) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[REAL_LT_DIV]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `(\x:real^1. lift(rh_bose_measure_axis t (abs(drop x)) *
                     n * max (drop x - a / n) (&0))) =
    (\x. n % (if a / n <= drop x
              then lift(rh_bose_measure_axis t (drop x) * (drop x - a / n))
              else vec 0))`
  ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; RH_BOSE_PROJ_AXIS_ABS] THEN ASM_SMT_TAC[LIFT_CMUL;
     LIFT_NUM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ABSOLUTELY_REAL_INTEGRABLE_ON; IMAGE_LIFT_UNIV; o_DEF;
    ABSOLUTELY_INTEGRABLE_CMUL; REAL_INTEGRAL; ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE;
    INTEGRAL_CMUL; ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE; DROP_CMUL; LIFT_DROP]);;

let RH_BOSE_MEASURE_INTEGRABLE_HINGE = prove
 (`!t (u:real^2) a.
        &0 < a ==> rh_bose_integrable t (\P. max (u dot P - a) (&0))`,
  ASM_SMT_TAC[RH_BOSE_MEASURE_LINTEGRAL_HINGE; RH_BOSE_OF_NONPOS]);;

let RH_BOSE_MEASURE_POTENTIAL_NONNEG = prove
 (`!t a. &0 < t /\ &0 < a ==> &0 <= rh_bose_measure_potential t a`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_bose_measure_potential;
    REAL_ARITH `&0 <= --x <=> x <= &0`] THEN
  SUBGOAL_THEN `exp(--(a / t)) < &1` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_EXP_0; REAL_EXP_MONO_LT; REAL_LT_DIV];
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_EXP_POS_LT; LOG_1; LOG_MONO_LE_IMP]);;

let RH_BOSE_MEASURE_INTEGRAL_HINGE = prove
 (`!t (u:real^2) a.
        &0 < t /\ &0 < a
        ==> rh_bose_integral t (\P. max (u dot P - a) (&0)) =
            norm u * rh_bose_measure_potential t (a / norm u)`,
  SIMP_TAC[RH_BOSE_MEASURE_LINTEGRAL_HINGE]);;
