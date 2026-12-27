(* ========================================================================= *)
(* Holomorphy of parametric measure integrals. An integral over a restricted *)
(* measure is the integral of the zero extension; a measurable function      *)
(* with an integrable bound is integrable. A parametric integral over a      *)
(* measure space is holomorphic under a local integrable bound (Cauchy       *)
(* estimates for the difference quotients). Helpers with one top-level user  *)
(* are local lets of that user.                                              *)
(* ========================================================================= *)
(* Pruned for this repository: 6 of the 11 theorems of this file are kept.   *)

needs "Multivariate/realanalysis.ml";;
needs "FLT/measureproduct.ml";;
needs "FLT/fundomain.ml";;
needs "FLT/mf_analysis.ml";;
needs "FLT/mf_theta.ml";;
needs "ANT/regulator.ml";;
needs "Multivariate/cauchy.ml";;

(* ------------------------------------------------------------------------- *)
(* Holomorphy of parametric integrals over a measure space.                  *)
(* ------------------------------------------------------------------------- *)

let MEASURE_INTEGRAL_NORM_LE_DOMINATED = prove
(`!(m:A measure_space) (f:A->complex) (g:A->real).
      measure_integrable m f /\ measure_real_integrable m g /\
      (!x. x IN measure_carrier m ==> norm(f x) <= g x)
      ==> norm(measure_integral m f) <= measure_real_integral m g`,
REPEAT STRIP_TAC THEN
ABBREV_TAC `j = measure_integral (m:A measure_space) (f:A->complex)` THEN
SUBGOAL_THEN `?u. norm(u:complex) <= &1 /\ Re(u * j) = norm(j:complex)`
STRIP_ASSUME_TAC THENL
 [ASM_CASES_TAC `j = Cx(&0)` THENL
   [ASM_SMT_TAC[COMPLEX_MUL_RZERO; RE_CX; COMPLEX_NORM_0];
    EXISTS_TAC `cnj j / Cx(norm(j:complex))` THEN
    SUBGOAL_THEN `cnj j / Cx(norm(j:complex)) * j = Cx(norm j)`
    SUBST1_TAC THENL
     [MP_TAC(SPEC `j:complex` COMPLEX_MUL_CNJ) THEN
      POP_ASSUM MP_TAC THEN CONV_TAC COMPLEX_FIELD;
      ASM_SMT_TAC[RE_CX; COMPLEX_NORM_DIV; COMPLEX_NORM_CNJ; COMPLEX_NORM_CX;
        REAL_ABS_NORM; REAL_DIV_REFL]]];
  ALL_TAC] THEN
MP_TAC(ISPECL [`m:A measure_space`; `f:A->complex`; `u:complex`]
  MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
SUBGOAL_THEN
 `norm(j:complex) = Re(measure_integral m (\x. u * (f:A->complex) x))`
SUBST1_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
RULE_ASSUM_TAC(REWRITE_RULE[measure_integrable]) THEN
REWRITE_TAC[measure_integral; RE_DEF] THEN
ASM_REWRITE_TAC[measure_integrable] THEN
SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
MATCH_MP_TAC MEASURE_REAL_INTEGRAL_LE_AE THEN
ASM_SIMP_TAC[DIMINDEX_2; ARITH] THEN
MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
REWRITE_TAC[GSYM RE_DEF] THEN
TRANS_TAC REAL_LE_TRANS `norm((u:complex) * f(x:A))` THEN CONJ_TAC THENL
 [MESON_TAC[COMPLEX_NORM_GE_RE_IM; REAL_ABS_LE; REAL_LE_TRANS];
  REWRITE_TAC[COMPLEX_NORM_MUL] THEN
  MATCH_MP_TAC(REAL_ARITH `(a:real) * b <= &1 * b /\ b <= c ==> a * b <= c`)
      THEN
  ASM_SIMP_TAC[REAL_LE_RMUL; NORM_POS_LE]]);;

let HOLOMORPHIC_BOUNDED_DERIVATIVE_BOUNDS = prove
(`!fh:complex->complex z0 d B.
   &0 < d /\ fh holomorphic_on ball(z0,d) /\
   (!w. w IN ball(z0,d) ==> norm(fh w) <= B)
   ==> norm(complex_derivative fh z0) <= &2 * B / d /\
       (!w. w IN cball(z0,d / &4)
            ==> norm(complex_derivative (complex_derivative fh) w) <=
                &8 * B / d pow 2)`,
REPEAT GEN_TAC THEN STRIP_TAC THEN
SUBGOAL_THEN `FACT 1 = 1 /\ FACT 2 = 2 /\
              (!f:complex->complex. higher_complex_derivative 2 f =
                   complex_derivative(complex_derivative f))`
STRIP_ASSUME_TAC THENL
 [REWRITE_TAC[FACT; num_CONV `2`; num_CONV `1`;
              higher_complex_derivative] THEN ARITH_TAC;
  ALL_TAC] THEN
SUBGOAL_THEN
 `!w r. dist(z0:complex,w) + r < d /\ &0 < r
        ==> fh continuous_on cball(w,r) /\ fh holomorphic_on ball(w,r) /\
            &0 < r /\ (!x. norm(w - x) = r ==> norm(fh x) <= B)`
ASSUME_TAC THENL
 [ASM_SMT_TAC[SUBSET_BALLS; DIST_SYM; HOLOMORPHIC_ON_IMP_CONTINUOUS_ON;
   HOLOMORPHIC_ON_SUBSET; BALL_SUBSET_CBALL; IN_CBALL;
   dist];
  ALL_TAC] THEN
CONJ_TAC THENL
 [MP_TAC(ISPECL [`fh:complex->complex`; `z0:complex`; `(d:real) / &2`;
   `B:real`;
                 `1`] CAUCHY_INEQUALITY) THEN
  ASM_REWRITE_TAC[HIGHER_COMPLEX_DERIVATIVE_1] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[DIST_REFL];
    MATCH_MP_TAC(REAL_ARITH `(a:real) = b ==> x <= a ==> x <= b`) THEN
    UNDISCH_TAC `&0 < (d:real)` THEN CONV_TAC REAL_FIELD];
  X_GEN_TAC `w:complex` THEN REWRITE_TAC[IN_CBALL] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`fh:complex->complex`; `w:complex`; `(d:real) / &2`;
    `B:real`;
                 `2`] CAUCHY_INEQUALITY) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC(REAL_ARITH `(a:real) = b ==> x <= a ==> x <= b`) THEN
    UNDISCH_TAC `&0 < (d:real)` THEN CONV_TAC REAL_FIELD]]);;

let HOLOMORPHIC_BOUNDED_QUADRATIC_REMAINDER = prove
(`!fh:complex->complex z0 d B.
   &0 < d /\ fh holomorphic_on ball(z0,d) /\
   (!w. w IN ball(z0,d) ==> norm(fh w) <= B)
   ==> !h. norm h <= d / &4
           ==> norm(fh(z0 + h) - fh z0 - h * complex_derivative fh z0) <=
               &8 * B / d pow 2 * norm h pow 2`,
REPEAT GEN_TAC THEN STRIP_TAC THEN
MP_TAC(SPEC_ALL HOLOMORPHIC_BOUNDED_DERIVATIVE_BOUNDS) THEN
ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
X_GEN_TAC `h:complex` THEN DISCH_TAC THEN
MP_TAC(ISPECL
 [`\i. higher_complex_derivative i (fh:complex->complex)`; `1`;
  `cball(z0:complex,d / &4)`; `&8 * B / d pow 2`] COMPLEX_TAYLOR) THEN
REWRITE_TAC[CONVEX_CBALL] THEN ANTS_TAC THENL
 [CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_AT_WITHIN THEN
    REWRITE_TAC[GSYM ADD1] THEN
    MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_HIGHER_COMPLEX_DERIVATIVE THEN
    EXISTS_TAC `ball(z0:complex,d)` THEN ASM_SMT_TAC[OPEN_BALL; IN_BALL;
      IN_CBALL];
    ASM_REWRITE_TAC[ARITH_RULE `1 + 1 = SUC(SUC 0)`;
                    higher_complex_derivative]];
  ALL_TAC] THEN
DISCH_THEN(MP_TAC o SPECL [`z0:complex`; `z0 + h:complex`]) THEN
REWRITE_TAC[IN_CBALL; DIST_REFL; COMPLEX_ADD_SUB;
            NORM_ARITH `dist(z0:complex,z0 + h) = norm h`] THEN
ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
REWRITE_TAC[ONE; VSUM_CLAUSES_NUMSEG; LE_0; higher_complex_derivative;
            complex_pow; FACT] THEN
CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[REAL_DIV_1; COMPLEX_DIV_1] THEN
MATCH_MP_TAC(REAL_ARITH `(a:real) = b /\ x = y ==> a <= x ==> b <= y`) THEN
CONJ_TAC THENL [AP_TERM_TAC THEN CONV_TAC COMPLEX_RING; CONV_TAC REAL_RING]);;

let MEASURE_MEASURABLE_COMPLEX_DERIVATIVE = prove
(`!(m:A measure_space) (f:complex->A->complex) z0 d.
   &0 < d /\
   (!z. z IN ball(z0,d) ==> measure_measurable m (f z)) /\
   (!a. a IN measure_carrier m
        ==> (\z. f z a) holomorphic_on ball(z0,d))
   ==> measure_measurable m (\a. complex_derivative (\z. f z a) z0)`,
REPEAT GEN_TAC THEN STRIP_TAC THEN
SUBGOAL_THEN `!n. &0 < d / (&n + &2) /\ d / (&n + &2) < d` ASSUME_TAC THENL
 [ASM_SMT_TAC[REAL_LT_DIV; REAL_LT_LDIV_EQ; REAL_ADD_LDISTRIB; REAL_LE_MUL];
  ALL_TAC] THEN
MATCH_MP_TAC MEASURE_MEASURABLE_SEQUENTIAL_LIMIT THEN
EXISTS_TAC
 `\n a. inv(d / (&n + &2)) %
        ((f:complex->A->complex) (z0 + Cx(d / (&n + &2))) a - f z0 a)` THEN
REWRITE_TAC[] THEN CONJ_TAC THENL
 [GEN_TAC THEN MATCH_MP_TAC MEASURE_MEASURABLE_CMUL THEN
  MATCH_MP_TAC MEASURE_MEASURABLE_SUB THEN REWRITE_TAC[ETA_AX] THEN
  CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[IN_BALL; DIST_REFL; COMPLEX_NORM_CX;
                  NORM_ARITH `dist(z0:complex,z0 + w) = norm w`] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN REAL_ARITH_TAC;
  ALL_TAC] THEN
X_GEN_TAC `a:A` THEN DISCH_TAC THEN
REWRITE_TAC[COMPLEX_CMUL; CX_INV] THEN ONCE_REWRITE_TAC[COMPLEX_MUL_SYM] THEN
REWRITE_TAC[GSYM complex_div] THEN
MP_TAC(ISPECL [`\z. (f:complex->A->complex) z a`; `ball(z0:complex,d)`;
               `z0:complex`] HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT) THEN
ASM_SIMP_TAC[OPEN_BALL; CENTRE_IN_BALL;
  GSYM HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE; HAS_COMPLEX_DERIVATIVE_AT] THEN
ONCE_REWRITE_TAC[GSYM WITHIN_UNIV] THEN
REWRITE_TAC[LIM_WITHIN_SEQUENTIALLY] THEN
DISCH_THEN(MP_TAC o SPEC `\n. z0 + Cx(d / (&n + &2))`) THEN
REWRITE_TAC[o_DEF; IN_DELETE; IN_UNIV; COMPLEX_ADD_SUB; CX_INJ;
            COMPLEX_RING `z0 + w = z0 <=> w = Cx(&0)`] THEN
DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[REAL_LT_IMP_NZ] THEN
GEN_REWRITE_TAC LAND_CONV [GSYM COMPLEX_ADD_RID] THEN
ASM_SIMP_TAC[LIM_ADD; LIM_CONST; CX_DIV; CX_ADD; complex_div;
  LIM_NULL_COMPLEX_LMUL; LIM_INV_N_OFFSET]);;

let MEASURE_INTEGRAL_HOLOMORPHIC_REMAINDER = prove
(`!(m:A measure_space) (f:complex->A->complex) g z0 d.
   &0 < d /\
   (!z. z IN ball(z0,d) ==> measure_measurable m (f z)) /\
   (!a. a IN measure_carrier m
        ==> (\z. f z a) holomorphic_on ball(z0,d)) /\
   measure_real_integrable m g /\
   (!z a. z IN ball(z0,d) /\ a IN measure_carrier m
          ==> norm(f z a) <= g a)
   ==> measure_integrable m (\a. complex_derivative (\z. f z a) z0) /\
       !h. norm h <= d / &4
           ==> norm(measure_integral m (f(z0 + h)) -
                    measure_integral m (f z0) -
                    measure_integral m
                      (\a. complex_derivative (\z. f z a) z0) * h)
               <= (&8 / d pow 2 * measure_real_integral m g) *
                  norm h pow 2`,
REPEAT GEN_TAC THEN STRIP_TAC THEN
SUBGOAL_THEN `!z. z IN ball(z0,d)
                  ==> measure_integrable m ((f:complex->A->complex) z)`
ASSUME_TAC THENL
 [ASM_SMT_TAC[MEASURE_INTEGRABLE_DOMINATED];
  ALL_TAC] THEN
SUBGOAL_THEN `measure_integrable m
               (\a. complex_derivative (\z. (f:complex->A->complex) z a)
                                       z0)`
ASSUME_TAC THENL
 [MATCH_MP_TAC MEASURE_INTEGRABLE_DOMINATED THEN EXISTS_TAC `\a. &2 / d *
     (g:A->real) a` THEN
  ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_LMUL] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[MEASURE_MEASURABLE_COMPLEX_DERIVATIVE];
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`\z. (f:complex->A->complex) z a`; `z0:complex`;
                   `d:real`; `(g:A->real) a`]
                     HOLOMORPHIC_BOUNDED_DERIVATIVE_BOUNDS) THEN
    ASM_SMT_TAC[]];
  ALL_TAC] THEN
ASM_REWRITE_TAC[] THEN X_GEN_TAC `h:complex` THEN DISCH_TAC THEN
SUBGOAL_THEN `z0 + h IN ball(z0:complex,d)` ASSUME_TAC THENL
 [REWRITE_TAC[IN_BALL; dist; COMPLEX_RING `z0 - (z0 + h):complex = --h`;
              NORM_NEG] THEN ASM_REAL_ARITH_TAC;
  ALL_TAC] THEN
SUBGOAL_THEN
 `measure_integral m ((f:complex->A->complex) (z0 + h)) -
  measure_integral m (f z0) -
  measure_integral m (\a. complex_derivative (\z. f z a) z0) * h =
  measure_integral m (\a. f (z0 + h) a - f z0 a -
                          h * complex_derivative (\z. f z a) z0)`
SUBST1_TAC THENL
 [ASM_SIMP_TAC[MEASURE_INTEGRAL_SUB; MEASURE_INTEGRAL_COMPLEX_LMUL;
               CENTRE_IN_BALL; ETA_AX] THEN
  CONV_TAC COMPLEX_RING;
  ALL_TAC] THEN
TRANS_TAC REAL_LE_TRANS
 `measure_real_integral m
   (\a. (&8 / d pow 2 * norm(h:complex) pow 2) * (g:A->real) a)` THEN
CONJ_TAC THENL
 [MATCH_MP_TAC MEASURE_INTEGRAL_NORM_LE_DOMINATED THEN
  ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_LMUL; MEASURE_INTEGRAL_SUB;
               MEASURE_INTEGRAL_COMPLEX_LMUL; ETA_AX; CENTRE_IN_BALL] THEN
  X_GEN_TAC `a:A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`\z. (f:complex->A->complex) z a`; `z0:complex`;
                 `d:real`; `(g:A->real) a`]
                   HOLOMORPHIC_BOUNDED_QUADRATIC_REMAINDER) THEN
  ASM_SMT_TAC[];
  ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_LMUL] THEN ASM_SMT_TAC[]]);;

let HOLOMORPHIC_ON_MEASURE_INTEGRAL_OF_LOCALLY_DOMINATED =
  prove
 (`!(m:A measure_space) (f:complex->A->complex) u.
      open u /\
      (!z. z IN u ==> measure_measurable m (f z)) /\
      (!a. a IN measure_carrier m ==> (\z. f z a) holomorphic_on u) /\
      (!z0. z0 IN u
            ==> ?e g. &0 < e /\ measure_real_integrable m g /\
                      !z a. z IN ball(z0,e) /\ a IN measure_carrier m
                            ==> norm(f z a) <= g a)
      ==> (\z. measure_integral m (f z)) holomorphic_on u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[HOLOMORPHIC_ON_OPEN] THEN
  X_GEN_TAC `z0:complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z0:complex`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e0:real`
   (X_CHOOSE_THEN `g:A->real` STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [OPEN_CONTAINS_BALL]) THEN
  DISCH_THEN(MP_TAC o SPEC `z0:complex`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`m:A measure_space`; `f:complex->A->complex`; `g:A->real`;
                 `z0:complex`; `min (e0:real) r`]
                   MEASURE_INTEGRAL_HOLOMORPHIC_REMAINDER) THEN
  ANTS_TAC THENL
   [SUBGOAL_THEN `ball(z0:complex,min e0 r) SUBSET u /\
                  ball(z0,min e0 r) SUBSET ball(z0,e0)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBSET_BALL];
      ALL_TAC] THEN
    ASM_SMT_TAC[HOLOMORPHIC_ON_SUBSET];
    ALL_TAC] THEN
  STRIP_TAC THEN
  EXISTS_TAC `measure_integral m
               (\a. complex_derivative (\z. (f:complex->A->complex) z a)
                                       z0)` THEN
  MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_QUADRATIC_REMAINDER THEN
  MAP_EVERY EXISTS_TAC
   [`min e0 r / &4`;
    `&8 / min e0 r pow 2 * measure_real_integral m (g:A->real)`] THEN
  ASM_SMT_TAC[]);;
