(* ========================================================================= *)
(* The mean value property of the Gaussian of Kudla and Millson.             *)
(*                                                                           *)
(* Let w0 be a point of the upper half-plane, and for a point z of the       *)
(* half-plane let                                                            *)
(*                                                                           *)
(*   cd = &1 + norm(z - w0) pow 2 / (&2 * Im z * Im w0)                      *)
(*                                                                           *)
(* be the hyperbolic cosine of the hyperbolic distance of z and w0, the      *)
(* radial variable about w0 of Modular/hyperbolic_mean_value.ml. For s > 0   *)
(* the Gaussian of Kudla and Millson in the radial variable is               *)
(*                                                                           *)
(*   kap_s(c) = (s c^2 / pi - 1 / (2 pi)) exp(-s (c^2 - 1))     (c >= 1).    *)
(*                                                                           *)
(* The radial function kap_s(cd) has the integral 1 for the invariant area   *)
(* element dx dy / y^2, and it reproduces the harmonic functions of at most  *)
(* exponential growth in the height: if f = H1 + cnj H2 on the half-plane    *)
(* with H1 and H2 holomorphic there, and f has the property halfplane_growth *)
(* of Modular/halfplane_growth.ml, that is,                                  *)
(* |f(z)| <= B exp(C (|z|^2 + 1) / Im z) on the half-plane for some          *)
(* constants B and C, then the integral of f(z) kap_s(cd) dx dy / y^2 over   *)
(* the half-plane converges absolutely, and it is f(w0). An integral of a    *)
(* product f g for dx dy / y^2 is the integral over upper_halfplane of       *)
(* (f z * g z) / Cx(Im z pow 2), as in Modular/hyperbolic_mean_value.ml.     *)
(*                                                                           *)
(* For a positive definite integral binary quadratic form q = (a,b,c), with  *)
(* a > 0 and the discriminant D = b^2 - 4 a c < 0, the function              *)
(* km_schwartz t q of Modular/ternary_theta.ml is kap_s(cd) for the root     *)
(* w0 = form_root q of q in the half-plane and s = t |D|. So its integral    *)
(* against such an f is the value of f at the root of q.                     *)
(*                                                                           *)
(* Main results:                                                             *)
(*   KM_RADIAL_INTEGRAL: the integral of kap_s over [1,oo) is 1 / (2 pi);    *)
(*     a primitive is -(c / (2 pi)) exp(-s (c^2 - 1)).                       *)
(*     KMV_HAS_INTEGRAL_HALFLINE: the integral over [a,oo) of the derivative *)
(*     of a function with the limit l at +oo is l minus the value at a.      *)
(*   KM_RADIAL_INTEGRABLE: for every real a the function                     *)
(*     exp(a c) (s c^2 / pi + 1 / (2 pi)) exp(-s (c^2 - 1)) is absolutely    *)
(*     integrable over [1,oo). KMV_KERNEL_BOUND: it is at most               *)
(*     exp(s + (a + 1)^2 / (2 s)) (2 / (pi e) + 1 / (2 pi)) exp(-c).         *)
(*   HALFPLANE_HEIGHT_RADIAL: the height (|z|^2 + 1) / Im z is at most a     *)
(*     constant times cd. KMV_HEIGHT_BOUND: the constant                     *)
(*     2 Im w0 (2 + (2 |w0|^2 + 1) / (Im w0)^2) will do.                     *)
(*   KMV_MEAN_VALUE_DOMINATED: the mean value property for a continuous      *)
(*     integrable radial kernel k such that |f k| has a continuous           *)
(*     integrable radial majorant: the integral of f(z) k(cd) dx dy / y^2    *)
(*     converges absolutely, and it is 2 pi f(w0) times the integral of k    *)
(*     over [1,oo).                                                          *)
(*   KM_RADIAL_MEAN_VALUE: the integral of f(z) kap_s(cd) dx dy / y^2 over   *)
(*     the half-plane is f(w0), for f = H1 + cnj H2 with halfplane_growth f. *)
(*   FORM_QZ_RADIAL, KM_SCHWARTZ_RADIAL: for the form q and its root w0,     *)
(*     form_qz q z - D = |D| cd^2, and km_schwartz t q z = kap_s(cd) with    *)
(*     s = t |D|.                                                            *)
(*   KM_MEAN_VALUE: the integral of f(z) km_schwartz t q z dx dy / y^2 over  *)
(*     the half-plane converges absolutely, and it is f(form_root q).        *)
(*                                                                           *)
(* Sources: S. Kudla and J. Millson, The theta correspondence and harmonic   *)
(* forms I (Mathematische Annalen 274, 1986), for the function. J. H.        *)
(* Bruinier and J. Funke, Traces of CM values of modular functions (Journal  *)
(* fuer die reine und angewandte Mathematik 594, 2006), Proposition 4.10     *)
(* and its proof in section 5, for the statement of KM_MEAN_VALUE: there f   *)
(* is holomorphic, and the integral is computed from the fact that the       *)
(* function of the form is ddc of a Green function of the root (S. Kudla,    *)
(* Central derivatives of Eisenstein series and height pairings, Annals of   *)
(* Mathematics 146, 1997, Proposition 11.1). Here it is proved from the mean *)
(* value property of H1 + cnj H2 over hyperbolic circles                     *)
(* (HYPERBOLIC_MEAN_VALUE; H. Iwaniec, Spectral Methods of Automorphic       *)
(* Forms, chapter 1, for radial kernels), for which the total mass of the    *)
(* kernel and a radial majorant of f times the kernel are all that is        *)
(* needed.                                                                   *)
(* ========================================================================= *)
(* Pruned for this repository: 20 of the 21 theorems of this file are kept.  *)

needs "Modular/halfplane_growth.ml";;
needs "Modular/ternary_theta.ml";;
needs "Modular/hyperbolic_mean_value.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Integrals over a half-line [a,oo) from a primitive with a limit at +oo,   *)
(* and the integral of exp(-x).                                              *)
(* ------------------------------------------------------------------------- *)

let KMV_HAS_INTEGRAL_HALFLINE = prove
 (`!(f:real^1->real^N) f' a l.
        (!x. a <= drop x ==> (f has_vector_derivative f' x) (at x)) /\
        ((\b. f(lift b)) --> l) at_posinfinity
        ==> (f' has_integral (l - f(lift a))) {x | a <= drop x}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!b. a <= b
        ==> ((f':real^1->real^N) has_integral (f(lift b) - f(lift a)))
            (interval[lift a,lift b])`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FUNDAMENTAL_THEOREM_OF_CALCULUS; LIFT_DROP; IN_INTERVAL_1;
                 HAS_VECTOR_DERIVATIVE_AT_WITHIN];
    ALL_TAC] THEN
  REWRITE_TAC[HAS_INTEGRAL_LIM_AT_POSINFINITY_GEN] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[integrable_on; INTEGRABLE_ON_NULL; CONTENT_EQ_0_1; LIFT_DROP];
    ALL_TAC] THEN
  MATCH_MP_TAC LIM_TRANSFORM_EVENTUALLY THEN
  EXISTS_TAC `\b. (f:real^1->real^N)(lift b) - f(lift a)` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[EVENTUALLY_AT_POSINFINITY; INTEGRAL_UNIQUE];
    MATCH_MP_TAC LIM_SUB THEN ASM_REWRITE_TAC[LIM_CONST]]);;

let KMV_EXP_INTEGRAL = prove
 (`!a. ((\x. lift(exp(--(drop x)))) has_integral lift(exp(--a)))
       {x | a <= drop x}`,
  GEN_TAC THEN
  MP_TAC(ISPECL
   [`\x. lift(--(exp(--(drop x))))`; `\x. lift(exp(--(drop x)))`;
    `a:real`; `vec 0:real^1`] KMV_HAS_INTEGRAL_HALFLINE) THEN
  REWRITE_TAC[LIFT_DROP; VECTOR_SUB_LZERO; GSYM LIFT_NEG; REAL_NEG_NEG] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[FORALL_LIFT; LIFT_DROP] THEN X_GEN_TAC `x:real` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `((\t. --(exp(--t))) has_real_derivative exp(--x)) (atreal x)`
    MP_TAC THENL
     [REAL_DIFF_TAC THEN REAL_ARITH_TAC;
      REWRITE_TAC[HAS_REAL_VECTOR_DERIVATIVE_AT; o_DEF]];
    ALL_TAC] THEN
  REWRITE_TAC[LIM_AT_POSINFINITY; DIST_0; NORM_LIFT; REAL_ABS_NEG;
              REAL_ABS_EXP; real_ge] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN EXISTS_TAC `&1 / e` THEN
  X_GEN_TAC `x:real` THEN ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN DISCH_TAC THEN
  SIMP_TAC[REAL_EXP_NEG; REAL_ARITH `inv x = &1 / x`; REAL_LT_LDIV_EQ;
    REAL_EXP_POS_LT] THEN
  TRANS_TAC REAL_LTE_TRANS `e * (&1 + x)` THEN
  ASM_SIMP_TAC[REAL_LE_LMUL_EQ; REAL_EXP_LE_X] THEN ASM_REAL_ARITH_TAC);;

let KMV_EXP_INTEGRABLE = prove
 (`!a. (\x. lift(exp(--(drop x)))) absolutely_integrable_on
       {x | a <= drop x}`,
  ASM_SMT_TAC[NONNEGATIVE_ABSOLUTELY_INTEGRABLE; DIMINDEX_1; drop;
    LIFT_DROP; REAL_EXP_POS_LE; KMV_EXP_INTEGRAL; integrable_on]);;

(* ------------------------------------------------------------------------- *)
(* A half-line is measurable, and a differentiable function of a real        *)
(* variable is continuous as a function on real^1.                           *)
(* ------------------------------------------------------------------------- *)

let KMV_HALFLINE_MEASURABLE = prove
 (`!a. lebesgue_measurable {x | a <= drop x}`,
  ASM_SMT_TAC[LEBESGUE_MEASURABLE_CONVEX; IS_INTERVAL_CONVEX_1;
    IS_INTERVAL_1]);;

let KMV_CONTINUOUS_ON_REAL = prove
 (`!g s. (!x. g real_differentiable atreal x)
         ==> (\x. lift(g(drop x))) continuous_on s`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON THEN
  X_GEN_TAC `x:real^1` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`g:real->real`; `drop x`]
    REAL_DIFFERENTIABLE_IMP_CONTINUOUS_ATREAL) THEN
  ASM_REWRITE_TAC[REAL_CONTINUOUS_CONTINUOUS_ATREAL; LIFT_DROP; o_DEF]);;

(* ------------------------------------------------------------------------- *)
(* The Gaussian of Kudla and Millson in the radial variable c >= 1:          *)
(* kap_s(c) = (s c^2 / pi - 1 / (2 pi)) exp(-s (c^2 - 1)) for s > 0. It is   *)
(* the derivative of -(c / (2 pi)) exp(-s (c^2 - 1)), which is -1 / (2 pi)   *)
(* at c = 1 and tends to 0 at +oo.                                           *)
(* ------------------------------------------------------------------------- *)

let KMV_GAUSS_TAIL = prove
 (`!s e. &0 < s /\ &0 < e
         ==> ?B. !x. B <= x
                     ==> &1 <= x /\ x * exp(--(s * (x pow 2 - &1))) < e`,
  REPEAT STRIP_TAC THEN EXISTS_TAC `&2 + &2 / (e * s)` THEN
  X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&2 <= x /\ &2 <= x * (e * s)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_LDIV_EQ; REAL_LT_DIV; REAL_LT_MUL];
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SIMP_TAC[REAL_EXP_NEG; GSYM real_div; REAL_LT_LDIV_EQ; REAL_EXP_POS_LT] THEN
  TRANS_TAC REAL_LTE_TRANS `e * (&1 + s * (x pow 2 - &1))` THEN
  ASM_SIMP_TAC[REAL_LE_LMUL_EQ; REAL_EXP_LE_X] THEN
  SUBGOAL_THEN
   `&0 <= (e * s) * (x pow 2 - &2) /\ &2 * x <= (x * (e * s)) * x`
  MP_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE;
        REAL_LT_MUL] THEN
      MP_TAC(SPECL [`2`; `&2`; `x:real`] REAL_POW_LE2) THEN
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC];
    ASM_REAL_ARITH_TAC]);;

let KM_RADIAL_INTEGRAL = prove
 (`!s. &0 < s
       ==> ((\x. Cx((s / pi * drop x pow 2 - inv(&2 * pi)) *
                    exp(--(s * (drop x pow 2 - &1)))))
            has_integral Cx(inv(&2 * pi))) {x | &1 <= drop x}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\x. Cx(--(drop x / (&2 * pi)) * exp(--(s * (drop x pow 2 - &1))))`;
    `\x. Cx((s / pi * drop x pow 2 - inv(&2 * pi)) *
            exp(--(s * (drop x pow 2 - &1))))`;
    `&1`; `Cx(&0)`] KMV_HAS_INTEGRAL_HALFLINE) THEN
  REWRITE_TAC[LIFT_DROP] THEN
  SUBGOAL_THEN
   `Cx(&0) - Cx(--(&1 / (&2 * pi)) * exp(--(s * (&1 pow 2 - &1)))) =
    Cx(inv(&2 * pi))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[CX_SUB; REAL_EXP_0];
    ALL_TAC] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `x:real^1` THEN DISCH_TAC THEN
    REWRITE_TAC[CX_MUL; CX_NEG; CX_DIV; CX_EXP; CX_SUB; CX_POW; CX_INV] THEN
    MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_REAL_COMPLEX THEN
    COMPLEX_DIFF_TAC THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[LIM_AT_POSINFINITY; DIST_CX; REAL_SUB_RZERO; real_ge] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`s:real`; `e * &2 * pi`] KMV_GAUSS_TAIL) THEN
  ASM_SIMP_TAC[REAL_LT_MUL; PI_POS; REAL_OF_NUM_LT; ARITH] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `B:real` THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `x:real` THEN
  MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `abs(--(x / (&2 * pi)) * exp(--(s * (x pow 2 - &1)))) =
    (x * exp(--(s * (x pow 2 - &1)))) / (&2 * pi)`
  SUBST1_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NEG; REAL_ABS_DIV; REAL_ABS_EXP;
                REAL_ABS_NUM; REAL_ABS_PI] THEN
    ASM_REAL_ARITH_TAC;
    ASM_SIMP_TAC[REAL_LT_LDIV_EQ; REAL_LT_MUL; PI_POS; REAL_OF_NUM_LT;
                 ARITH]]);;

(* ------------------------------------------------------------------------- *)
(* The Gaussian against an exponential: for every real a,                    *)
(*   exp(a c) (s c^2 / pi + 1 / (2 pi)) exp(-s (c^2 - 1)) <= K exp(-c)       *)
(* with K = exp(s + (a + 1)^2 / (2 s)) (2 / (pi e) + 1 / (2 pi)), because    *)
(* (a + 1) c - s c^2 / 2 <= (a + 1)^2 / (2 s) and u exp(-u) <= 1 / e for     *)
(* u = s c^2 / 2. So the left side is integrable over [1,oo), and so is      *)
(* kap_s, whose absolute value is at most the left side with a = 0.          *)
(* ------------------------------------------------------------------------- *)

let KMV_POLY_POS = prove
 (`!s c. &0 < s
         ==> &0 <= s / pi * c pow 2 /\ &0 <= inv(&2 * pi) /\
             &0 <= s / pi * c pow 2 + inv(&2 * pi)`,
  ASM_SMT_TAC[REAL_LE_DIV; REAL_LE_MUL; REAL_LE_POW_2; PI_POS_LE;
    REAL_LE_INV_EQ]);;

let KMV_KERNEL_BOUND = prove
 (`!s a c. &0 < s
           ==> exp(a * c) * (s / pi * c pow 2 + inv(&2 * pi)) *
               exp(--(s * (c pow 2 - &1))) <=
               (exp(s + (a + &1) pow 2 / (&2 * s)) *
                (&2 / (pi * exp(&1)) + inv(&2 * pi))) * exp(--c)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `u = s * c pow 2 / &2` THEN
  SUBGOAL_THEN `&0 <= u` ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_SIMP_TAC[REAL_LE_DIV; REAL_LE_POW_2; REAL_LT_IMP_LE; REAL_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `exp(a * c) * (s / pi * c pow 2 + inv(&2 * pi)) *
    exp(--(s * (c pow 2 - &1))) =
    (exp(s + (a + &1) * c - u) *
     ((s / pi * c pow 2 + inv(&2 * pi)) * exp(--u))) * exp(--c)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(REAL_RING
     `e1 * e3 = e4 * e5 * e6
      ==> e1 * p * e3 = (e4 * p * e5) * e6:real`) THEN
    ASM_SMT_TAC[REAL_EXP_ADD];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN
  REWRITE_TAC[REAL_EXP_POS_LE; REAL_EXP_MONO_LE] THEN REPEAT CONJ_TAC THENL
   [EXPAND_TAC "u" THEN
    SUBGOAL_THEN `&0 <= (s * c - (a + &1)) pow 2 / (&2 * s)` MP_TAC THENL
     [ASM_SMT_TAC[REAL_LE_DIV; REAL_LE_POW_2];
      ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH
     `x = u - b + k ==> &0 <= x ==> s + b - u <= s + k`) THEN
    UNDISCH_TAC `&0 < s` THEN CONV_TAC REAL_FIELD;
    ASM_SIMP_TAC[REAL_LE_MUL; REAL_EXP_POS_LE; KMV_POLY_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `u * exp(--u) <= inv(exp(&1)) /\ exp(--u) <= &1`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[GSYM REAL_EXP_NEG] THEN
      TRANS_TAC REAL_LE_TRANS `exp(u - &1) * exp(--u)` THEN
      ASM_SMT_TAC[REAL_LE_RMUL; REAL_EXP_POS_LE; REAL_EXP_LE_X; REAL_EXP_ADD];
      ASM_SMT_TAC[REAL_EXP_0; REAL_EXP_MONO_LE]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(s / pi * c pow 2 + inv(&2 * pi)) * exp(--u) =
    &2 / pi * (u * exp(--u)) + inv(&2 * pi) * exp(--u) /\
    &2 / (pi * exp(&1)) + inv(&2 * pi) =
    &2 / pi * inv(exp(&1)) + inv(&2 * pi) * &1`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [ASM_SMT_TAC[real_div; REAL_INV_MUL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_LMUL; REAL_LE_ADD2; REAL_LE_MUL; REAL_LE_DIV; REAL_POS;
               PI_POS_LE; REAL_LE_INV_EQ]);;

let KM_RADIAL_INTEGRABLE = prove
 (`!s a. &0 < s
         ==> (\x. lift(exp(a * drop x) *
                       (s / pi * drop x pow 2 + inv(&2 * pi)) *
                       exp(--(s * (drop x pow 2 - &1)))))
             absolutely_integrable_on {x | &1 <= drop x}`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_ABSOLUTELY_INTEGRABLE THEN
  EXISTS_TAC
   `\x. (exp(s + (a + &1) pow 2 / (&2 * s)) *
         (&2 / (pi * exp(&1)) + inv(&2 * pi))) % lift(exp(--(drop x)))` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_IMP_MEASURABLE_ON_LEBESGUE_MEASURABLE_SUBSET THEN
    REWRITE_TAC[KMV_HALFLINE_MEASURABLE] THEN
    MATCH_MP_TAC KMV_CONTINUOUS_ON_REAL THEN GEN_TAC THEN
    REAL_DIFFERENTIABLE_TAC THEN REWRITE_TAC[PI_NZ];
    ASM_SIMP_TAC[INTEGRABLE_CMUL; ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE;
                 KMV_EXP_INTEGRABLE];
    ASM_SMT_TAC[NORM_LIFT; DROP_CMUL; LIFT_DROP; KMV_KERNEL_BOUND; REAL_LE_MUL;
      REAL_EXP_POS_LE; KMV_POLY_POS]]);;

let KMV_KERNEL_INTEGRABLE = prove
 (`!s. &0 < s
       ==> (\x. Cx((s / pi * drop x pow 2 - inv(&2 * pi)) *
                   exp(--(s * (drop x pow 2 - &1)))))
           continuous_on {x | &1 <= drop x} /\
           (\x. Cx((s / pi * drop x pow 2 - inv(&2 * pi)) *
                   exp(--(s * (drop x pow 2 - &1)))))
           absolutely_integrable_on {x | &1 <= drop x}`,
  GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [REWRITE_TAC[CONTINUOUS_ON_CX_LIFT] THEN
    MATCH_MP_TAC KMV_CONTINUOUS_ON_REAL THEN GEN_TAC THEN
    REAL_DIFFERENTIABLE_TAC THEN REWRITE_TAC[PI_NZ];
    DISCH_TAC] THEN
  MATCH_MP_TAC MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_ABSOLUTELY_INTEGRABLE THEN
  EXISTS_TAC
   `\x. lift(exp(&0 * drop x) *
             (s / pi * drop x pow 2 + inv(&2 * pi)) *
             exp(--(s * (drop x pow 2 - &1))))` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_IMP_MEASURABLE_ON_LEBESGUE_MEASURABLE_SUBSET THEN
    ASM_REWRITE_TAC[KMV_HALFLINE_MEASURABLE];
    ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE; KM_RADIAL_INTEGRABLE];
    ASM_SMT_TAC[LIFT_DROP; COMPLEX_NORM_CX; REAL_ABS_MUL; REAL_ABS_EXP;
      REAL_EXP_0; REAL_MUL_LID; REAL_LE_RMUL; KMV_POLY_POS]]);;

(* ------------------------------------------------------------------------- *)
(* The height (|z|^2 + 1) / Im z of Modular/halfplane_growth.ml is at most a *)
(* constant times the radial variable about any point w0 = x0 + i y0 of the  *)
(* upper half-plane. With N = |z - w0|^2 + 2 y y0 = (x - x0)^2 + y^2 + y0^2  *)
(* the radial variable is N / (2 y y0), and for the constant                 *)
(* 2 y0 (2 + (2 |w0|^2 + 1) / y0^2) the inequality is                        *)
(*   (x^2 + y^2 + 1) y0^2 <= (2 x0^2 + 4 y0^2 + 1) N;                        *)
(* the difference of the two sides is                                        *)
(*   y0^2 ((x - 2 x0)^2 + 2 (x - x0)^2 + 3 y^2 + 4 y0^2) +                   *)
(*   (2 x0^2 + 1) ((x - x0)^2 + y^2).                                        *)
(* ------------------------------------------------------------------------- *)

let KMV_HEIGHT_BOUND_REAL = prove
 (`!x y x0 y0:real.
        &0 < y /\ &0 < y0
        ==> (x pow 2 + y pow 2 + &1) / y <=
            (&2 * y0 * (&2 + (&2 * (x0 pow 2 + y0 pow 2) + &1) / y0 pow 2)) *
            (&1 + ((x - x0) pow 2 + (y - y0) pow 2) / (&2 * y * y0))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(&2 * y0 * (&2 + (&2 * (x0 pow 2 + y0 pow 2) + &1) / y0 pow 2)) *
    (&1 + ((x - x0) pow 2 + (y - y0) pow 2) / (&2 * y * y0)) =
    ((&2 * x0 pow 2 + &4 * y0 pow 2 + &1) *
     ((x - x0) pow 2 + y pow 2 + y0 pow 2)) / y0 pow 2 / y`
  SUBST1_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`&0 < y`; `&0 < y0`] THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_DIV2_EQ; REAL_LE_RDIV_EQ; REAL_POW_LT] THEN
  SUBGOAL_THEN
   `&0 <= y0 pow 2 *
          ((x - &2 * x0) pow 2 + &2 * (x - x0) pow 2 + &3 * y pow 2 +
           &4 * y0 pow 2) /\
    &0 <= (&2 * x0 pow 2 + &1) * ((x - x0) pow 2 + y pow 2)`
  MP_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL; REAL_LE_POW_2];
    REAL_ARITH_TAC]);;

let KMV_HEIGHT_BOUND = prove
 (`!w0 z. w0 IN upper_halfplane /\ z IN upper_halfplane
          ==> (norm z pow 2 + &1) / Im z <=
              (&2 * Im w0 * (&2 + (&2 * norm w0 pow 2 + &1) / Im w0 pow 2)) *
              (&1 + norm(z - w0) pow 2 / (&2 * Im z * Im w0))`,
  SIMP_TAC[IN_UPPER_HALFPLANE; COMPLEX_SQNORM; RE_SUB; IM_SUB;
    GSYM REAL_ADD_ASSOC; KMV_HEIGHT_BOUND_REAL]);;

let HALFPLANE_HEIGHT_RADIAL = prove
 (`!w0. w0 IN upper_halfplane
        ==> ?A. &0 < A /\
                !z. z IN upper_halfplane
                    ==> (norm z pow 2 + &1) / Im z <=
                        A * (&1 + norm(z - w0) pow 2 / (&2 * Im z * Im w0))`,
  GEN_TAC THEN DISCH_TAC THEN
  EXISTS_TAC
   `&2 * Im w0 * (&2 + (&2 * norm w0 pow 2 + &1) / Im w0 pow 2)` THEN
  ASM_SMT_TAC[KMV_HEIGHT_BOUND; IN_UPPER_HALFPLANE; REAL_LT_MUL; REAL_LE_DIV;
    REAL_LE_POW_2]);;

(* ------------------------------------------------------------------------- *)
(* The mean value property for a radial kernel k about w0 such that f k has  *)
(* a radial majorant g that is integrable over [1,oo): then f k is           *)
(* absolutely integrable for dx dy / y^2, and its integral is f(w0) times    *)
(* 2 pi times the integral of k over [1,oo).                                 *)
(* ------------------------------------------------------------------------- *)

let KMV_MEAN_VALUE_DOMINATED = prove
 (`!f H1 H2 (k:real->complex) (g:real->real) w0.
        w0 IN upper_halfplane /\
        H1 holomorphic_on upper_halfplane /\
        H2 holomorphic_on upper_halfplane /\
        (!z. z IN upper_halfplane ==> f z = H1 z + cnj(H2 z)) /\
        (\x. k(drop x)) continuous_on {x | &1 <= drop x} /\
        (\x. k(drop x)) absolutely_integrable_on {x | &1 <= drop x} /\
        (\x. lift(g(drop x))) continuous_on {x | &1 <= drop x} /\
        (\x. lift(g(drop x))) absolutely_integrable_on {x | &1 <= drop x} /\
        (!z. z IN upper_halfplane
             ==> norm(f z *
                      k(&1 + norm(z - w0) pow 2 / (&2 * Im z * Im w0))) <=
                 g(&1 + norm(z - w0) pow 2 / (&2 * Im z * Im w0)))
        ==> (\z. (f z * k(&1 + norm(z - w0) pow 2 / (&2 * Im z * Im w0))) /
                 Cx(Im z pow 2))
            absolutely_integrable_on upper_halfplane /\
            integral upper_halfplane
              (\z. (f z * k(&1 + norm(z - w0) pow 2 / (&2 * Im z * Im w0))) /
                   Cx(Im z pow 2)) =
            f w0 * Cx(&2 * pi) * integral {x | &1 <= drop x} (\x. k(drop x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL HYPERBOLIC_RADIAL_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\c:real. lift(g c)`; `w0:complex`]
    HYPERBOLIC_RADIAL_INTEGRAL_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC
      MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_ABSOLUTELY_INTEGRABLE THEN
    EXISTS_TAC
     `\z. inv(Im z pow 2) %
          lift(g(&1 + norm(z - w0) pow 2 / (&2 * Im z * Im w0)))` THEN
    REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN
       `(\z. (f z * k(&1 + norm(z - w0) pow 2 / (&2 * Im z * Im w0))) /
             Cx(Im z pow 2)) =
        (\z. f z * k(&1 + norm(z - w0) pow 2 / (&2 * Im z * Im w0)) /
                   Cx(Im z pow 2))`
      SUBST1_TAC THENL
       [REWRITE_TAC[complex_div; COMPLEX_MUL_ASSOC];
        ALL_TAC] THEN
      MATCH_MP_TAC MEASURABLE_ON_COMPLEX_MUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC
          CONTINUOUS_IMP_MEASURABLE_ON_LEBESGUE_MEASURABLE_SUBSET THEN
        SIMP_TAC[LEBESGUE_MEASURABLE_OPEN; OPEN_UPPER_HALFPLANE] THEN
        MATCH_MP_TAC CONTINUOUS_ON_EQ THEN
        EXISTS_TAC `\z:complex. H1 z + cnj(H2 z)` THEN
        ASM_SIMP_TAC[] THEN MATCH_MP_TAC CONTINUOUS_ON_ADD THEN
        ASM_SIMP_TAC[HOLOMORPHIC_ON_IMP_CONTINUOUS_ON] THEN
        MATCH_MP_TAC(REWRITE_RULE[o_DEF] CONTINUOUS_ON_COMPOSE) THEN
        ASM_SIMP_TAC[HOLOMORPHIC_ON_IMP_CONTINUOUS_ON; CONTINUOUS_ON_CNJ];
        MATCH_MP_TAC INTEGRABLE_IMP_MEASURABLE THEN
        ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE]];
      ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE];
      ASM_SMT_TAC[DROP_CMUL; LIFT_DROP; COMPLEX_NORM_DIV; COMPLEX_NORM_CX;
        real_div; REAL_LE_LMUL;
        REAL_LE_POW_2; REAL_LE_INV_EQ]];
    MP_TAC(SPEC_ALL HYPERBOLIC_MEAN_VALUE) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The Gaussian of Kudla and Millson reproduces the functions H1 + cnj H2    *)
(* of at most exponential growth in the height: if |f(z)| <= B exp(C h(z))   *)
(* with the height h(z) = (|z|^2 + 1) / Im z, and h <= A cd for the radial   *)
(* variable cd about w0, then |f kap_s(cd)| is at most the radial function   *)
(* B exp(C A cd) (s cd^2 / pi + 1 / (2 pi)) exp(-s (cd^2 - 1)).              *)
(* ------------------------------------------------------------------------- *)

let KM_RADIAL_MEAN_VALUE = prove
 (`!f H1 H2 s w0.
      w0 IN upper_halfplane /\
      H1 holomorphic_on upper_halfplane /\
      H2 holomorphic_on upper_halfplane /\
      (!z. z IN upper_halfplane ==> f z = H1 z + cnj(H2 z)) /\
      halfplane_growth f /\ &0 < s
      ==> (\z. (f z *
                Cx((s / pi *
                    (&1 + norm(z - w0) pow 2 / (&2 * Im z * Im w0)) pow 2 -
                    inv(&2 * pi)) *
                   exp(--(s *
                          ((&1 + norm(z - w0) pow 2 / (&2 * Im z * Im w0))
                           pow 2 - &1))))) /
               Cx(Im z pow 2))
          absolutely_integrable_on upper_halfplane /\
          integral upper_halfplane
            (\z. (f z *
                  Cx((s / pi *
                      (&1 + norm(z - w0) pow 2 / (&2 * Im z * Im w0)) pow 2 -
                      inv(&2 * pi)) *
                     exp(--(s *
                            ((&1 + norm(z - w0) pow 2 / (&2 * Im z * Im w0))
                             pow 2 - &1))))) /
                 Cx(Im z pow 2)) =
          f w0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HALFPLANE_GROWTH_POS] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `B:real` (X_CHOOSE_THEN `c:real`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPEC_ALL HALFPLANE_HEIGHT_RADIAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `A:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC `s:real` KMV_KERNEL_INTEGRABLE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`f:complex->complex`; `H1:complex->complex`; `H2:complex->complex`;
    `\x. Cx((s / pi * x pow 2 - inv(&2 * pi)) *
            exp(--(s * (x pow 2 - &1))))`;
    `\x. B * exp((c * A) * x) * (s / pi * x pow 2 + inv(&2 * pi)) *
         exp(--(s * (x pow 2 - &1)))`;
    `w0:complex`] KMV_MEAN_VALUE_DOMINATED) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC KMV_CONTINUOUS_ON_REAL THEN GEN_TAC THEN
      REAL_DIFFERENTIABLE_TAC THEN REWRITE_TAC[PI_NZ];
      ONCE_REWRITE_TAC[LIFT_CMUL] THEN
      ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_CMUL; KM_RADIAL_INTEGRABLE];
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      REWRITE_TAC[COMPLEX_NORM_MUL] THEN
      GEN_REWRITE_TAC RAND_CONV [REAL_MUL_ASSOC] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[NORM_POS_LE] THEN
      CONJ_TAC THENL
       [TRANS_TAC REAL_LE_TRANS
         `B * exp(c * (norm(z:complex) pow 2 + &1) / Im z)` THEN
        ASM_SIMP_TAC[REAL_LE_LMUL_EQ; REAL_EXP_MONO_LE;
                     GSYM REAL_MUL_ASSOC];
        REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_MUL; REAL_ABS_EXP] THEN
        ASM_SMT_TAC[REAL_LE_RMUL; REAL_EXP_POS_LE; KMV_POLY_POS]]];
    ALL_TAC] THEN
  ASM_SMT_TAC[KM_RADIAL_INTEGRAL; INTEGRAL_UNIQUE; CX_MUL; REAL_MUL_RINV;
    PI_NZ; COMPLEX_MUL_RID]);;

(* ------------------------------------------------------------------------- *)
(* A positive definite form q = (a,b,c) and its root w0 = x0 + i y0, with    *)
(* x0 = -b / (2 a) and y0 = sqrt(-D) / (2 a). For z = x + i y,               *)
(* a x^2 + b x + c = a ((x - x0)^2 + y0^2), so                               *)
(*   Q - D = (a y + (a x^2 + b x + c) / y)^2                                 *)
(*         = (a / y)^2 (|z - w0|^2 + 2 y y0)^2 = (2 a y0)^2 cd^2 = -D cd^2.  *)
(* ------------------------------------------------------------------------- *)

let FORM_QZ_RADIAL = prove
 (`!a b c z.
      &0 < a /\ form_disc(a,b,c) < &0 /\ z IN upper_halfplane
      ==> form_qz (a,b,c) z - real_of_int(form_disc(a,b,c)) =
          --(real_of_int(form_disc(a,b,c))) *
          (&1 + norm(z - form_root(a,b,c)) pow 2 /
                (&2 * Im z * Im(form_root(a,b,c)))) pow 2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_UPPER_HALFPLANE] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `&0 < real_of_int a /\ &0 < real_of_int(&4 * a * c - b pow 2)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[form_disc];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FORM_QZ_SUB_DISC; COMPLEX_SQNORM; RE_SUB; IM_SUB;
    FORM_ROOT_RE_IM; KMK_FORM_DISC] THEN
  MP_TAC(SPEC `real_of_int(&4 * a * c - b pow 2)` SQRT_POW_2) THEN
  MP_TAC(SPEC `real_of_int(&4 * a * c - b pow 2)` SQRT_POS_LT) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE; int_sub_th; int_mul_th; int_pow_th;
    int_of_num_th] THEN
  MAP_EVERY UNDISCH_TAC [`&0 < real_of_int a`; `&0 < Im z`] THEN
  CONV_TAC REAL_FIELD);;

let KM_SCHWARTZ_RADIAL = prove
 (`!t a b c z.
      &0 < a /\ form_disc(a,b,c) < &0 /\ z IN upper_halfplane
      ==> km_schwartz t (a,b,c) z =
          ((t * --(real_of_int(form_disc(a,b,c)))) / pi *
           (&1 + norm(z - form_root(a,b,c)) pow 2 /
                 (&2 * Im z * Im(form_root(a,b,c)))) pow 2 -
           inv(&2 * pi)) *
          exp(--((t * --(real_of_int(form_disc(a,b,c)))) *
                 ((&1 + norm(z - form_root(a,b,c)) pow 2 /
                        (&2 * Im z * Im(form_root(a,b,c)))) pow 2 - &1)))`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP FORM_QZ_RADIAL) THEN
  REWRITE_TAC[km_schwartz] THEN
  DISCH_THEN(fun th ->
    SUBST1_TAC(MATCH_MP
     (REAL_ARITH `q - d = --d * u ==> q = --d * (u - &1)`) th)) THEN
  ASM_SMT_TAC[]);;

let KMV_FORM_ROOT = prove
 (`!a b c. &0 < a /\ form_disc(a,b,c) < &0
           ==> form_root(a,b,c) IN upper_halfplane /\
               &0 < --(real_of_int(form_disc(a,b,c)))`,
  ASM_SMT_TAC[FORM_ROOT; form_disc]);;

let KM_MEAN_VALUE = prove
 (`!f H1 H2 t a b c.
      H1 holomorphic_on upper_halfplane /\
      H2 holomorphic_on upper_halfplane /\
      (!z. z IN upper_halfplane ==> f z = H1 z + cnj(H2 z)) /\
      halfplane_growth f /\
      &0 < t /\ &0 < a /\ form_disc(a,b,c) < &0
      ==> (\z. (f z * Cx(km_schwartz t (a,b,c) z)) / Cx(Im z pow 2))
          absolutely_integrable_on upper_halfplane /\
          integral upper_halfplane
            (\z. (f z * Cx(km_schwartz t (a,b,c) z)) / Cx(Im z pow 2)) =
          f(form_root(a,b,c))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`f:complex->complex`; `H1:complex->complex`; `H2:complex->complex`;
    `t * --(real_of_int(form_disc(a,b,c)))`; `form_root(a,b,c)`]
   KM_RADIAL_MEAN_VALUE) THEN
  ASM_SMT_TAC[REAL_LT_MUL; HMV_ABSOLUTE_INTEGRAL_EQ_IMP;
    KM_SCHWARTZ_RADIAL; KMV_FORM_ROOT]);;
