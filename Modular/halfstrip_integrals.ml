(* ========================================================================= *)
(* Integrals over half-lines and over the part of the standard fundamental   *)
(* domain of the modular group above a height.                               *)
(*                                                                           *)
(* GAUSSIAN_MOMENT_HALFLINE: for c > 0, a < m and m >= 0, the first moment   *)
(* of the Gaussian exp(-c (y - m)^2) over the half-line y >= a is            *)
(* m sqrt(pi / c) up to an exponentially small error:                        *)
(*                                                                           *)
(*   | int_a^oo y exp(-c (y - m)^2) dy - m sqrt(pi / c) |                    *)
(*     <= exp(-c (m - a)^2) (1 / (2 c) + m / (c (m - a))).                   *)
(*                                                                           *)
(* Indeed y = (y - m) + m. The integral of (y - m) exp(-c (y - m)^2) over    *)
(* y >= a is exp(-c (a - m)^2) / (2 c), by the fundamental theorem of        *)
(* calculus on a half-line (HALFSTRIP_FTC_HALFLINE). The integral of         *)
(* exp(-c (y - m)^2) over the whole line is sqrt(pi / c), and its part over  *)
(* y <= a is at most exp(-c (m - a)^2) / (c (m - a)), the integral of        *)
(* exp(-c (m - a) (m - y)) there, since (y - m)^2 >= (m - a) (m - y) for     *)
(* y <= a < m (HALFSTRIP_GAUSSIAN_SHIFT_HALFLINE).                           *)
(*                                                                           *)
(* MODULAR_FUNDAMENTAL_DOMAIN_ABOVE: above a height Y >= 1 the standard      *)
(* fundamental domain |Re z| <= 1/2, |z| >= 1 of the modular group (J.-P.    *)
(* Serre, A Course in Arithmetic, VII.1.2) is the half strip                 *)
(* |Re z| <= 1/2, Im z >= Y.                                                 *)
(*                                                                           *)
(* MODULAR_FUNDAMENTAL_DOMAIN_TAIL_AREA: the area of that part for the       *)
(* hyperbolic area element dx dy / y^2 is 1 / Y.                             *)
(*                                                                           *)
(* HAS_INTEGRAL_HALFSTRIP: Fubini's theorem on a half strip. If f is         *)
(* absolutely integrable over the half strip |Re z| <= 1/2, Im z >= Y, then  *)
(* the integrals of f over the horizontal segments, as a function of the     *)
(* height y, have the integral of f over the half strip as their integral    *)
(* over y >= Y. The values of f are vectors, so that the theorem applies to  *)
(* complex functions and to lift o g for a real function g.                  *)
(* ========================================================================= *)

needs "Modular/petersson.ml";;
needs "Multivariate/poisson_summation.ml";;
needs "Modular/harmonic_weight_one.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The fundamental theorem of calculus on a half-line: if f has the          *)
(* derivative f' on x >= a and f tends to l at +oo, then the integral of f'  *)
(* over x >= a is l - f(a).                                                  *)
(* ------------------------------------------------------------------------- *)

let HALFSTRIP_IMAGE_LIFT_HALFLINE = prove
 (`!a. IMAGE lift {x | a <= x} = {t | a <= drop t}`,
  ASM_SMT_TAC[SURJECTIVE_IMAGE_EQ; LIFT_DROP]);;

let HALFSTRIP_FTC_HALFLINE = prove
 (`!f f' a l.
        (!x. a <= x ==> (f has_real_derivative f' x) (atreal x)) /\
        (f ---> l) at_posinfinity
        ==> (f' has_real_integral (l - f a)) {x | a <= x}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!b. a <= b ==> (f' has_real_integral (f b - f a)) (real_interval[a,b])`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS; IN_REAL_INTERVAL;
     HAS_REAL_DERIVATIVE_ATREAL_WITHIN];
    ALL_TAC] THEN
  REWRITE_TAC[has_real_integral; HALFSTRIP_IMAGE_LIFT_HALFLINE;
    HAS_INTEGRAL_LIM_AT_POSINFINITY_GEN] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `b:real` THEN ASM_CASES_TAC `a <= b` THENL
     [ASM_SMT_TAC[HAS_REAL_INTEGRAL; integrable_on];
      ASM_SMT_TAC[INTEGRABLE_ON_NULL; CONTENT_EQ_0_1; LIFT_DROP]];
    ALL_TAC] THEN
  MATCH_MP_TAC LIM_TRANSFORM_EVENTUALLY THEN
  EXISTS_TAC `\b. lift((f:real->real) b - f a)` THEN CONJ_TAC THENL
   [REWRITE_TAC[EVENTUALLY_AT_POSINFINITY; real_ge] THEN
    EXISTS_TAC `a:real` THEN ASM_SMT_TAC[INTEGRAL_UNIQUE; HAS_REAL_INTEGRAL];
    REWRITE_TAC[LIFT_SUB] THEN MATCH_MP_TAC LIM_SUB THEN
    ASM_SMT_TAC[LIM_CONST; TENDSTO_REAL; o_DEF]]);;

let HALFSTRIP_REALLIM_EXP_NEG = prove
 (`!f. (!B. ?b. !x. x >= b ==> B <= f x)
       ==> ((\x. exp(--(f x))) ---> &0) at_posinfinity`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[REALLIM_AT_POSINFINITY] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `inv(e:real)`) THEN
  MATCH_MP_TAC MONO_EXISTS THEN ASM_SMT_TAC[REAL_ABS_EXP; REAL_EXP_NEG;
    REAL_LT_LINV; REAL_EXP_LE_X]);;

(* ------------------------------------------------------------------------- *)
(* The first moment of a Gaussian on a half-line.                            *)
(* ------------------------------------------------------------------------- *)

let HALFSTRIP_GAUSSIAN_FIRST_MOMENT = prove
 (`!c m a. &0 < c
           ==> ((\y. (y - m) * exp(--(c * (y - m) pow 2))) has_real_integral
                exp(--(c * (a - m) pow 2)) / (&2 * c)) {y | a <= y}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\y. --(exp(--(c * (y - m) pow 2)) / (&2 * c))`;
    `\y. (y - m) * exp(--(c * (y - m) pow 2))`; `a:real`; `&0`]
   HALFSTRIP_FTC_HALFLINE) THEN
  REWRITE_TAC[REAL_ARITH `&0 - --x:real = x`] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `y:real` THEN DISCH_TAC THEN REAL_DIFF_TAC THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    UNDISCH_TAC `&0 < c` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [GSYM REAL_NEG_0] THEN
  MATCH_MP_TAC REALLIM_NEG THEN REWRITE_TAC[real_div] THEN
  MATCH_MP_TAC REALLIM_NULL_RMUL THEN
  MATCH_MP_TAC HALFSTRIP_REALLIM_EXP_NEG THEN
  X_GEN_TAC `B:real` THEN EXISTS_TAC `m + &1 + abs B / c` THEN
  X_GEN_TAC `y:real` THEN REWRITE_TAC[real_ge] THEN DISCH_TAC THEN
  TRANS_TAC REAL_LE_TRANS `c * (abs B / c)` THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_DIV_LMUL; REAL_LT_IMP_NZ] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
  TRANS_TAC REAL_LE_TRANS `(y - m) * &1` THEN ASM_SMT_TAC[REAL_POW_2;
    REAL_LE_LMUL; REAL_LE_DIV]);;

let HALFSTRIP_GAUSSIAN_SHIFT_HALFLINE = prove
 (`!c m a. &0 < c /\ a < m
           ==> ?J. ((\y. exp(--(c * (y - m) pow 2))) has_real_integral
                    (sqrt(pi / c) - J)) {y | a <= y} /\
                   &0 <= J /\
                   J <= exp(--(c * (m - a) pow 2)) / (c * (m - a))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `g = \y. exp(--(c * (y - m) pow 2))` THEN
  SUBGOAL_THEN `(g has_real_integral sqrt(pi / c)) (:real)` ASSUME_TAC THENL
   [MP_TAC(SPEC `c:real` HAS_REAL_INTEGRAL_GAUSSIAN) THEN
    ASM_REWRITE_TAC[has_real_integral; IMAGE_LIFT_UNIV] THEN
    MP_TAC(ISPECL
     [`lift o (\x. exp(--(c * x pow 2))) o drop`; `lift(sqrt(pi / c))`;
      `(:real^1)`; `lift(--m)`] HAS_INTEGRAL_TRANSLATION) THEN
    REWRITE_TAC[TRANSLATION_UNIV] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    ASM_SMT_TAC[o_THM; DROP_ADD; LIFT_DROP];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y:real. &0 <= g y` ASSUME_TAC THENL
   [EXPAND_TAC "g" THEN REWRITE_TAC[REAL_EXP_POS_LE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `g real_integrable_on {y:real | y <= a} /\
    g real_integrable_on {y:real | a <= y}`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_INTEGRABLE_ON_SUBINTERVAL_GEN THEN
    EXISTS_TAC `(:real)` THEN
    ASM_SMT_TAC[is_realinterval; real_integrable_on];
    ALL_TAC] THEN
  EXISTS_TAC `real_integral {y:real | y <= a} g` THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`g:real->real`; `real_integral {y:real | y <= a} g`;
      `real_integral {y:real | a <= y} g`;
      `{y:real | y <= a}`; `{y:real | a <= y}`]
     HAS_REAL_INTEGRAL_UNION) THEN
    ASM_REWRITE_TAC[GSYM HAS_REAL_INTEGRAL_INTEGRAL] THEN
    SUBGOAL_THEN
     `{y:real | y <= a} INTER {y | a <= y} = {a} /\
      {y:real | y <= a} UNION {y | a <= y} = (:real)`
     (fun th -> REWRITE_TAC[th; REAL_NEGLIGIBLE_SING])
    THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    ASM_SMT_TAC[HAS_REAL_INTEGRAL_UNIQUE; HAS_REAL_INTEGRAL_INTEGRAL];
    MATCH_MP_TAC REAL_INTEGRAL_POS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC HAS_REAL_INTEGRAL_LE THEN
  MAP_EVERY EXISTS_TAC
   [`g:real->real`; `\y. exp(--((c * (m - a)) * (m - y)))`;
    `{y:real | y <= a}`] THEN
  ASM_REWRITE_TAC[GSYM HAS_REAL_INTEGRAL_INTEGRAL; IN_ELIM_THM] THEN
  SUBGOAL_THEN `&0 < c * (m - a)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `{y:real | y <= a} = IMAGE (--) {x | --a <= x}`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC SURJECTIVE_IMAGE_EQ THEN
      REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
       [X_GEN_TAC `y:real` THEN DISCH_TAC THEN EXISTS_TAC `--y:real` THEN
        ASM_REAL_ARITH_TAC;
        REAL_ARITH_TAC];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM HAS_REAL_INTEGRAL_REFLECT_GEN] THEN
    MP_TAC(ISPECL
     [`\x. --(exp(--((c * (m - a)) * (m - --x))) / (c * (m - a)))`;
      `\x. exp(--((c * (m - a)) * (m - --x)))`; `--a:real`; `&0`]
     HALFSTRIP_FTC_HALFLINE) THEN
    REWRITE_TAC[REAL_ARITH `&0 - --x:real = x`; REAL_NEG_NEG;
      REAL_ARITH `(c * (m - a)) * (m - a) = (c:real) * (m - a) pow 2`] THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [X_GEN_TAC `x:real` THEN DISCH_TAC THEN REAL_DIFF_TAC THEN
      UNDISCH_TAC `&0 < c * (m - a)` THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [GSYM REAL_NEG_0] THEN
    MATCH_MP_TAC REALLIM_NEG THEN REWRITE_TAC[real_div] THEN
    MATCH_MP_TAC REALLIM_NULL_RMUL THEN
    MATCH_MP_TAC HALFSTRIP_REALLIM_EXP_NEG THEN
    X_GEN_TAC `B:real` THEN EXISTS_TAC `(B:real) / (c * (m - a)) - m` THEN
    ASM_SMT_TAC[REAL_LE_LDIV_EQ];
    X_GEN_TAC `y:real` THEN DISCH_TAC THEN EXPAND_TAC "g" THEN
    REWRITE_TAC[REAL_EXP_MONO_LE; REAL_LE_NEG2;
      REAL_ARITH `(c:real) * (y - m) pow 2 = c * ((m - y) * (m - y))`;
      GSYM REAL_MUL_ASSOC] THEN
    ASM_SMT_TAC[REAL_LE_RMUL]]);;

let GAUSSIAN_MOMENT_HALFLINE = prove
 (`!c m a.
        &0 < c /\ a < m /\ &0 <= m
        ==> (\y. y * exp(--(c * (y - m) pow 2))) real_integrable_on
            {y | a <= y} /\
            abs(real_integral {y | a <= y}
                  (\y. y * exp(--(c * (y - m) pow 2))) -
                m * sqrt(pi / c)) <=
            exp(--(c * (m - a) pow 2)) * (inv(&2 * c) + m / (c * (m - a)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL HALFSTRIP_GAUSSIAN_SHIFT_HALFLINE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `J:real`
   (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(MP_TAC o SPEC `m:real` o MATCH_MP HAS_REAL_INTEGRAL_LMUL) THEN
  MP_TAC(SPEC_ALL HALFSTRIP_GAUSSIAN_FIRST_MOMENT) THEN
  ASM_REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP HAS_REAL_INTEGRAL_ADD) THEN
  REWRITE_TAC[REAL_ARITH `(y - m) * e + m * e:real = y * e`] THEN
  SUBGOAL_THEN
   `exp(--(c * (a - m) pow 2)) = exp(--(c * (m - a) pow 2))`
  SUBST1_TAC THENL [AP_TERM_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC[real_integrable_on]; ALL_TAC] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP REAL_INTEGRAL_UNIQUE) THEN
  ABBREV_TAC `E = exp(--(c * (m - a) pow 2))` THEN
  SUBGOAL_THEN
   `&0 <= E * inv(&2 * c) /\ &0 <= m * J /\
    m * J <= m * (E / (c * (m - a)))`
  MP_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL; REAL_EXP_POS_LE; REAL_LE_INV_EQ; REAL_LE_LMUL];
    REWRITE_TAC[real_div] THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The standard fundamental domain above the height 1 is a half strip.       *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FUNDAMENTAL_DOMAIN_ABOVE = prove
 (`!Y. &1 <= Y
      ==> {z | z IN modular_fundamental_domain /\ Y <= Im z} =
          {z | abs(Re z) <= &1 / &2 /\ Y <= Im z}`,
  ASM_SMT_TAC[IN_MODULAR_FUNDAMENTAL_DOMAIN;
    COMPLEX_NORM_GE_RE_IM]);;

(* ------------------------------------------------------------------------- *)
(* Fubini's theorem on a half strip: first over the horizontal segments.     *)
(* ------------------------------------------------------------------------- *)

let HAS_INTEGRAL_HALFSTRIP = prove
 (`!(f:complex->real^N) Y.
        f absolutely_integrable_on {z | abs(Re z) <= &1 / &2 /\ Y <= Im z}
        ==> ((\y. integral (interval[lift(--(&1 / &2)),lift(&1 / &2)])
                    (\x. f(Cx(drop x) + ii * Cx(drop y))))
             has_integral
             integral {z | abs(Re z) <= &1 / &2 /\ Y <= Im z} f)
            {y | Y <= drop y}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC
   `\z. if z IN {z | abs(Re z) <= &1 / &2 /\ Y <= Im z}
        then (f:complex->real^N) z else vec 0`
   FUBINI_COMPLEX) THEN
  ASM_REWRITE_TAC[ABSOLUTELY_INTEGRABLE_RESTRICT_UNIV;
                  INTEGRAL_RESTRICT_UNIV] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (MP_TAC o MATCH_MP ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE)
   (SUBST1_TAC o SYM)) THEN
  REWRITE_TAC[HAS_INTEGRAL_INTEGRAL] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM HAS_INTEGRAL_RESTRICT_UNIV] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:real^1` THEN
  REWRITE_TAC[IN_ELIM_THM; RE; IM] THEN
  ASM_CASES_TAC `Y <= drop(y:real^1)` THEN ASM_REWRITE_TAC[INTEGRAL_0] THEN
  SUBGOAL_THEN
   `!x:real^1. abs(drop x) <= &1 / &2 <=>
               x IN interval[lift(--(&1 / &2)),lift(&1 / &2)]`
   (fun th -> REWRITE_TAC[th])
  THENL
   [REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP] THEN REAL_ARITH_TAC;
    REWRITE_TAC[INTEGRAL_RESTRICT_UNIV; COMPLEX_TRAD]]);;

(* ------------------------------------------------------------------------- *)
(* The hyperbolic area of the standard fundamental domain above a height.    *)
(* ------------------------------------------------------------------------- *)

let HALFSTRIP_HAS_REAL_INTEGRAL_INV_POW_2 = prove
 (`!Y. &0 < Y
       ==> ((\y. inv(y pow 2)) has_real_integral inv Y) {y | Y <= y}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\y:real. --inv y`; `\y:real. inv(y pow 2)`; `Y:real`; `&0`]
    HALFSTRIP_FTC_HALFLINE) THEN
  REWRITE_TAC[REAL_ARITH `&0 - --x:real = x`] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `y:real` THEN DISCH_TAC THEN REAL_DIFF_TAC THEN
    ASM_SMT_TAC[];
    REWRITE_TAC[REALLIM_AT_POSINFINITY; real_ge] THEN
    X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    EXISTS_TAC `inv e + &1` THEN ASM_SMT_TAC[REAL_ABS_INV; REAL_LT_LINV]]);;

let MODULAR_FUNDAMENTAL_DOMAIN_TAIL_AREA = prove
 (`!Y. &1 <= Y
      ==> integral {z | z IN modular_fundamental_domain /\ Y <= Im z}
                   (\z. lift(inv(Im z pow 2))) =
          lift(inv Y)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[MODULAR_FUNDAMENTAL_DOMAIN_ABOVE] THEN
  MATCH_MP_TAC(ISPEC `\y:real^1. lift(inv(drop y pow 2))`
    HAS_INTEGRAL_UNIQUE) THEN
  EXISTS_TAC `{y:real^1 | Y <= drop y}` THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`\z:complex. lift(inv(Im z pow 2))`; `Y:real`]
      HAS_INTEGRAL_HALFSTRIP) THEN
    ANTS_TAC THENL
     [MP_TAC(SPECL [`--(&1 / &2)`; `&1 / &2`; `Y:real`]
        ABSOLUTELY_INTEGRABLE_INV_IM_POW_2_STRIP) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SIMP_TAC[IM_ADD; IM_CX; IM_MUL_II; RE_CX; REAL_ADD_LID; INTEGRAL_CONST;
      CONTENT_1; LIFT_DROP; REAL_ARITH `--(&1 / &2) <= &1 / &2`;
      REAL_ARITH `&1 / &2 - --(&1 / &2) = &1`; VECTOR_MUL_LID];
    MP_TAC(SPEC `Y:real` HALFSTRIP_HAS_REAL_INTEGRAL_INV_POW_2) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[has_real_integral; HALFSTRIP_IMAGE_LIFT_HALFLINE; o_DEF]]);;
