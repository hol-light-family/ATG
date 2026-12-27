(* ========================================================================= *)
(* Measure lemmas for the convergence arguments of the automorphic forms     *)
(* layer.                                                                    *)
(*                                                                           *)
(* Fatou. MEASURE_FATOU is Fatou's lemma for integrable real functions f n   *)
(* that are nonnegative almost everywhere and converge almost everywhere to  *)
(* an integrable h, in the form: for every e > 0, eventually                 *)
(* measure_real_integral m h - e <= measure_real_integral m (f n).           *)
(* TENDSTO_LINTEGRAL_NHDS_ZERO_OF_LE_OF_LIMSUP_LINTEGRAL_LE: if 0 <= f n <=  *)
(* g n, f n -> 0 and g n -> h almost everywhere, and for every e > 0         *)
(* eventually the integral of g n is at most that of h plus e, then the      *)
(* integrals of f n tend to 0. It is the sequential form, with integrable    *)
(* real functions.                                                           *)
(*                                                                           *)
(* Dominated convergence. From                                               *)
(* TENDSTO_LINTEGRAL_NHDS_ZERO_OF_LE_OF_LIMSUP_LINTEGRAL_LE with g n = 2 h:  *)
(* MEASURE_REAL_DOMINATED_CONVERGENCE (real f n with abs(f n x) <= h x       *)
(* almost everywhere, h and g integrable, f n -> g almost everywhere: the    *)
(* integrals of f n tend to that of g); MEASURE_DOMINATED_CONVERGENCE, the   *)
(* same for real^N, componentwise; HAS_VECTOR_DERIVATIVE_MEASURE_INTEGRAL,   *)
(* differentiation under the integral in a real^1 parameter t: f t           *)
(* integrable for t near t0, f' integrable, norm(f t x - f t0 x) <= b x *    *)
(* norm(t - t0) with b integrable, and the derivative f' x of t -> f t x at  *)
(* t0, almost everywhere (with f' integrable as a hypothesis).               *)
(*                                                                           *)
(* The proof steps of MEASURE_FATOU are indented local lets: dev_fatou_p1,   *)
(* dev_fatou_p2, dev_fatou_p3 and dev_fatou_core.                            *)
(* ========================================================================= *)
(* Pruned for this repository: 9 of the 57 theorems of this file are kept.   *)

needs "FLT/measureintegral.ml";;
needs "FLT/measureproduct.ml";;
needs "FLT/haarmeasure.ml";;

let MEASURE_FATOU_DEV_FATOU_P1 = prove
 (`!(a:num->real) n.
     (!k. &0 <= a k)
     ==> &0 <= --sup {--a k | n <= k} /\
         --sup {--a k | n <= k} <= a n /\
         --sup {--a k | n <= k} <= --sup {--a k | SUC n <= k} /\
         (!j. n <= j ==> --sup {--a k | n <= k} <= a j)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `!n. ~({--(a:num->real) k | n <= k} = {}) /\
                    (!x. x IN {--a k | n <= k} ==> x <= &0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j. n <= j ==> --sup {--(a:num->real) k | n <= k} <= a j`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    ONCE_REWRITE_TAC[REAL_ARITH `--(s:real) <= x <=> --x <= s`] THEN
    ASM_SMT_TAC[ELEMENT_LE_SUP];
    ALL_TAC] THEN
  ASM_SIMP_TAC[LE_REFL] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_SUP_LE];
    REWRITE_TAC[REAL_LE_NEG2] THEN MATCH_MP_TAC REAL_SUP_LE_SUBSET THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]]);;

let MEASURE_FATOU_DEV_FATOU_P2 = prove
 (`!(a:num->real) l.
     (!k. &0 <= a k) /\ (a ---> l) sequentially
     ==> ((\n. --sup {--a k | n <= k}) ---> l) sequentially /\
         (!n. --sup {--a k | n <= k} <= l)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[REALLIM_SEQUENTIALLY] THEN X_GEN_TAC `e:real` THEN
    DISCH_TAC THEN
    UNDISCH_TAC `((a:num->real) ---> l) sequentially` THEN
    REWRITE_TAC[REALLIM_SEQUENTIALLY] THEN
    DISCH_THEN(MP_TAC o SPEC `e / &2`) THEN ASM_REWRITE_TAC[REAL_HALF] THEN
    DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN EXISTS_TAC `N:num` THEN
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `sup {--(a:num->real) k | n <= k} <= e / &2 - l` ASSUME_TAC
      THENL
     [MATCH_MP_TAC REAL_SUP_LE THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    ASM_SMT_TAC[MEASURE_FATOU_DEV_FATOU_P1];
    X_GEN_TAC `n:num` THEN ASM_SMT_TAC[REALLIM_LBOUND; TRIVIAL_LIMIT_SEQUENTIALLY;
      EVENTUALLY_SEQUENTIALLY; MEASURE_FATOU_DEV_FATOU_P1]]);;

let MEASURE_FATOU_DEV_FATOU_P3 = prove
 (`!(m:A measure_space) (f:num->A->real) n.
     (!k. measure_measurable m (lift o f k)) /\
     (!k x. x IN measure_carrier m ==> &0 <= f k x)
     ==> measure_measurable m (lift o (\x. --sup {--f k x | n <= k}))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC MEASURE_MEASURABLE_REAL_NEG THEN
  REWRITE_TAC[MEASURE_MEASURABLE_REAL] THEN X_GEN_TAC `t:real` THEN
  SUBGOAL_THEN
   `{x | x IN measure_carrier m /\ t < sup {--(f:num->A->real) k x | n <= k}}
     =
    UNIONS {{x | x IN measure_carrier m /\ t < --f k x} | n <= k}`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[EXTENSION; UNIONS_GSPEC; IN_ELIM_THM] THEN X_GEN_TAC `x:A`
     THEN
    ASM_CASES_TAC `(x:A) IN measure_carrier m` THEN ASM_REWRITE_TAC[GSYM REAL_NOT_LE] THEN
    MP_TAC(ISPECL [`{--(f:num->A->real) k x | n <= k}`; `t:real`]
                  REAL_SUP_LE_EQ) THEN
    ASM_SMT_TAC[];
    MATCH_MP_TAC MEASURE_SETS_UNIONS THEN CONJ_TAC THENL
     [ONCE_REWRITE_TAC[SIMPLE_IMAGE_GEN] THEN ASM_SMT_TAC[COUNTABLE_IMAGE; COUNTABLE_SUBSET_NUM];
      ASM_SMT_TAC[MEASURE_MEASURABLE_REAL_NEG; MEASURE_MEASURABLE_REAL]]]);;

let MEASURE_FATOU_DEV_FATOU_CORE = prove
 (`!(m:A measure_space) (f:num->A->real) h e.
     (!n. measure_real_integrable m (f n)) /\
     (!n x. x IN measure_carrier m ==> &0 <= f n x) /\
     measure_real_integrable m h /\
     measure_ae m (\x. ((\n. f n x) ---> h x) sequentially) /\ &0 < e
     ==> eventually (\n. measure_real_integral m h - e <=
                         measure_real_integral m (f n)) sequentially`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `g = \n (x:A). --sup {--(f:num->A->real) k x | n <= k}` THEN
  SUBGOAL_THEN
   `!n x. x IN measure_carrier m
          ==> &0 <= (g:num->A->real) n x /\ g n x <= f n x /\
              g n x <= g (SUC n) x`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN EXPAND_TAC "g" THEN
    ASM_SIMP_TAC[MEASURE_FATOU_DEV_FATOU_P1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. measure_real_integrable m ((g:num->A->real) n) /\
        measure_real_integral m (g n) <= measure_real_integral m (f n)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[MEASURE_REAL_INTEGRABLE_POS_MONO; MEASURE_FATOU_DEV_FATOU_P3;
     MEASURE_REAL_INTEGRABLE_IMP_MEASURABLE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. measure_real_integral m ((g:num->A->real) n) <=
        measure_real_integral m h`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC MEASURE_REAL_INTEGRAL_LE_AE THEN
    ASM_REWRITE_TAC[] THEN MEASURE_AE_ASSUMS_TAC THEN
    X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    EXPAND_TAC "g" THEN
    ASM_SIMP_TAC[MEASURE_FATOU_DEV_FATOU_P2];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `g:num->A->real`;
                 `measure_real_integral m (h:A->real)`]
                MEASURE_MONOTONE_CONVERGENCE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[MEASURE_AE_TRIVIAL];
    DISCH_THEN(X_CHOOSE_THEN `g':A->real` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `measure_real_integral m (g':A->real) = measure_real_integral m h`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`m:A measure_space`; `h:A->real`; `g':A->real`]
                  MEASURE_REAL_INTEGRAL_AE_EQ) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [MEASURE_AE_ASSUMS_TAC THEN X_GEN_TAC `x:A` THEN STRIP_TAC THEN
      MATCH_MP_TAC(ISPEC `sequentially` REALLIM_UNIQUE) THEN
      EXISTS_TAC `\n. (g:num->A->real) n x` THEN
      ASM_REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN
      EXPAND_TAC "g" THEN
      ASM_SMT_TAC[MEASURE_FATOU_DEV_FATOU_P2];
      SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_SMT_TAC[REALLIM_SEQUENTIALLY; EVENTUALLY_SEQUENTIALLY]);;

(* ------------------------------------------------------------------------- *)
(* Fatou's lemma (almost everywhere convergent form) and                     *)
(* TENDSTO_LINTEGRAL_NHDS_ZERO_OF_LE_OF_LIMSUP_LINTEGRAL_LE.                 *)
(* ------------------------------------------------------------------------- *)

let MEASURE_FATOU =
  prove
   (`!(m:A measure_space) (f:num->A->real) h.
        (!n. measure_real_integrable m (f n)) /\ (!n. measure_ae m (\x. &0 <= f
          n x)) /\ measure_real_integrable m h /\
        measure_ae m (\x. ((\n. f n x) ---> h x) sequentially)
        ==> !e. &0 < e ==> eventually (\n. measure_real_integral m h - e <=
          measure_real_integral m (f n)) sequentially`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!n. measure_real_integrable m (\x. max ((f:num->A->real) n x) (&0)) /\
          measure_real_integral m (\x. max (f n x) (&0)) =
          measure_real_integral m (f n)`
    ASSUME_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC MEASURE_REAL_INTEGRAL_AE_EQ THEN
      ASM_REWRITE_TAC[] THEN MEASURE_AE_ASSUMS_TAC THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`m:A measure_space`; `\n (x:A). max ((f:num->A->real) n x)
      (&0)`;
                   `h:A->real`; `e:real`] MEASURE_FATOU_DEV_FATOU_CORE) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL [REPEAT STRIP_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
      MEASURE_AE_ASSUMS_TAC THEN X_GEN_TAC `x:A` THEN STRIP_TAC THEN
      SUBGOAL_THEN `!n. max ((f:num->A->real) n x) (&0) = f n x`
       (fun th -> ASM_REWRITE_TAC[th]) THEN
      ASM_SIMP_TAC[REAL_ARITH `&0 <= (a:real) ==> max a (&0) = a`];
      SIMP_TAC[]]);;

let TENDSTO_LINTEGRAL_NHDS_ZERO_OF_LE_OF_LIMSUP_LINTEGRAL_LE =
  prove
   (`!(m:A measure_space) (f:num->A->real) (g:num->A->real) h.
        (!n. measure_real_integrable m (f n)) /\ (!n. measure_real_integrable m
          (g n)) /\ measure_real_integrable m h /\
        (!n. measure_ae m (\x. &0 <= f n x /\ f n x <= g n x)) /\
        measure_ae m (\x. ((\n. f n x) ---> &0) sequentially) /\
        measure_ae m (\x. ((\n. g n x) ---> h x) sequentially) /\
        (!e. &0 < e ==> eventually (\n. measure_real_integral m (g n) <=
          measure_real_integral m h + e) sequentially)
        ==> ((\n. measure_real_integral m (f n)) ---> &0) sequentially`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `!n. &0 <= measure_real_integral m ((f:num->A->real) n)`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      MATCH_MP_TAC(REAL_ARITH `!a b:real. a = &0 /\ a <= b ==> &0 <= b`) THEN
      EXISTS_TAC `measure_real_integral m (\x:A. &0)` THEN CONJ_TAC THENL
       [REWRITE_TAC[MEASURE_REAL_INTEGRAL_ZERO]; ALL_TAC] THEN
      MATCH_MP_TAC MEASURE_REAL_INTEGRAL_LE_AE THEN
      ASM_REWRITE_TAC[MEASURE_REAL_INTEGRAL_ZERO] THEN
      MEASURE_AE_ASSUMS_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!n. measure_real_integrable m (\x. (g:num->A->real) n x - f n x) /\
          measure_real_integral m (\x. g n x - f n x) =
          measure_real_integral m (g n) - measure_real_integral m (f n)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[MEASURE_REAL_INTEGRAL_SUB];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`m:A measure_space`;
                   `\n (x:A). (g:num->A->real) n x - f n x`; `h:A->real`]
                  MEASURE_FATOU) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [GEN_TAC THEN MEASURE_AE_ASSUMS_TAC THEN SIMP_TAC[REAL_SUB_LE];
        MEASURE_AE_ASSUMS_TAC THEN ASM_SMT_TAC[REALLIM_SUB]];
      ALL_TAC] THEN
    DISCH_TAC THEN REWRITE_TAC[REALLIM_SEQUENTIALLY] THEN
    X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `e / &3`) THEN
    ASM_SMT_TAC[EVENTUALLY_SEQUENTIALLY]);;

(* ------------------------------------------------------------------------- *)
(* Dominated convergence and differentiation under measure_integral.         *)
(* ------------------------------------------------------------------------- *)

let MEASURE_REAL_DOMINATED_CONVERGENCE = prove
 (`!(m:A measure_space) (f:num->A->real) g h.
     (!n. measure_real_integrable m (f n)) /\ measure_real_integrable m g /\
     measure_real_integrable m h /\
     (!n. measure_ae m (\x. abs(f n x) <= h x)) /\
     measure_ae m (\x. ((\n. f n x) ---> g x) sequentially)
     ==> ((\n. measure_real_integral m (f n)) ---> measure_real_integral m g)
         sequentially`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!n. measure_real_integrable m (\x:A. (f:num->A->real) n x - g x)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[MEASURE_REAL_INTEGRAL_SUB]; ALL_TAC] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `\n x:A. abs((f:num->A->real) n x - g x)`;
                 `\n:num x:A. &2 * (h:A->real) x`; `\x:A. &2 * (h:A->real) x`]
         TENDSTO_LINTEGRAL_NHDS_ZERO_OF_LE_OF_LIMSUP_LINTEGRAL_LE) THEN
  ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_ABS_BOUND; MEASURE_REAL_INTEGRAL_LMUL] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [X_GEN_TAC `n:num` THEN MEASURE_AE_ASSUMS_TAC THEN
      X_GEN_TAC `x:A` THEN STRIP_TAC THEN
      SUBGOAL_THEN `abs((g:A->real) x) <= h x` MP_TAC THENL
       [ASM_SMT_TAC[REALLIM_UBOUND; REALLIM_ABS; TRIVIAL_LIMIT_SEQUENTIALLY;
          EVENTUALLY_SEQUENTIALLY];
        FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN REAL_ARITH_TAC];
      MEASURE_AE_ASSUMS_TAC THEN ASM_SMT_TAC[REALLIM_NULL_ABS; REALLIM_NULL];
      MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN REWRITE_TAC[REALLIM_CONST];
      ASM_SMT_TAC[EVENTUALLY_SEQUENTIALLY]];
    DISCH_TAC] THEN
  ONCE_REWRITE_TAC[REALLIM_NULL] THEN MATCH_MP_TAC REALLIM_NULL_COMPARISON THEN
  EXISTS_TAC
   `\n. measure_real_integral m (\x:A. abs((f:num->A->real) n x - g x))` THEN
  ASM_REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `0` THEN
  ASM_SMT_TAC[MEASURE_REAL_INTEGRAL_SUB; MEASURE_REAL_INTEGRAL_ABS_BOUND]);;

let MEASURE_DOMINATED_CONVERGENCE = prove
 (`!(m:A measure_space) (f:num->A->real^N) g h.
     (!n. measure_integrable m (f n)) /\ measure_integrable m g /\
     measure_real_integrable m h /\
     (!n. measure_ae m (\x. norm(f n x) <= h x)) /\
     measure_ae m (\x. ((\n. f n x) --> g x) sequentially)
     ==> ((\n. measure_integral m (f n)) --> measure_integral m g)
         sequentially`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[LIM_COMPONENTWISE_LIFT] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[MEASURE_INTEGRAL_COMPONENT] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `\n x:A. (f:num->A->real^N) n x$i`;
                 `\x:A. (g:A->real^N) x$i`; `h:A->real`]
         MEASURE_REAL_DOMINATED_CONVERGENCE) THEN
  REWRITE_TAC[TENDSTO_REAL; o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[MEASURE_INTEGRAL_COMPONENT] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[MEASURE_INTEGRAL_COMPONENT];
    X_GEN_TAC `n:num` THEN MEASURE_AE_ASSUMS_TAC THEN
    ASM_SMT_TAC[COMPONENT_LE_NORM];
    MEASURE_AE_ASSUMS_TAC THEN ASM_SMT_TAC[LIM_COMPONENTWISE_LIFT]]);;

let HAS_VECTOR_DERIVATIVE_MEASURE_INTEGRAL = prove
 (`!(m:A measure_space) (f:real^1->A->real^N) f' b t0 r.
     &0 < r /\
     (!t. dist(t,t0) < r ==> measure_integrable m (f t)) /\
     measure_integrable m f' /\ measure_real_integrable m b /\
     measure_ae m (\x. !t. dist(t,t0) < r
                          ==> norm(f t x - f t0 x) <= b x * norm(t - t0)) /\
     measure_ae m (\x. ((\t. f t x) has_vector_derivative f' x) (at t0))
     ==> ((\t. measure_integral m (f t)) has_vector_derivative
          measure_integral m f') (at t0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[HAS_VECTOR_DERIVATIVE_AT_1D] THEN
  ONCE_REWRITE_TAC[GSYM WITHIN_UNIV] THEN
  REWRITE_TAC[LIM_WITHIN_SEQUENTIALLY; IN_UNIV; IN_DELETE; o_DEF] THEN
  X_GEN_TAC `s:num->real^1` THEN STRIP_TAC THEN
  SUBGOAL_THEN `?N. !n. N <= n ==> dist((s:num->real^1) n,t0) < r`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[LIM_SEQUENTIALLY]; ALL_TAC] THEN
  MATCH_MP_TAC SEQ_OFFSET_REV THEN EXISTS_TAC `N:num` THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!i. measure_integrable m
          (\x:A. inv(drop((s:num->real^1)(i + N) - t0)) %
                 ((f:real^1->A->real^N) (s(i + N)) x - f t0 x)) /\
        measure_integral m
          (\x:A. inv(drop(s(i + N) - t0)) % (f (s(i + N)) x - f t0 x)) =
        inv(drop(s(i + N) - t0)) %
        (measure_integral m (f (s(i + N))) - measure_integral m (f t0))`
  (LABEL_TAC "q") THENL
   [ASM_SMT_TAC[DIST_REFL; MEASURE_INTEGRAL_SUB;
     MEASURE_INTEGRAL_CMUL];
    ALL_TAC] THEN
  REMOVE_THEN "q" (fun th ->
    ASSUME_TAC(GEN `i:num` (CONJUNCT1(SPEC `i:num` th))) THEN
    REWRITE_TAC[GSYM(CONJUNCT2(SPEC `i:num` th))]) THEN
  MATCH_MP_TAC MEASURE_DOMINATED_CONVERGENCE THEN EXISTS_TAC `b:A->real` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN MEASURE_AE_ASSUMS_TAC THEN
    ASM_SMT_TAC[NORM_MUL; REAL_ABS_INV; NORM_1; NORM_POS_LT;
      VECTOR_SUB_EQ; real_div; REAL_LE_LDIV_EQ];
    MEASURE_AE_ASSUMS_TAC THEN X_GEN_TAC `x:A` THEN
    REWRITE_TAC[HAS_VECTOR_DERIVATIVE_AT_1D] THEN
    ONCE_REWRITE_TAC[GSYM WITHIN_UNIV] THEN
    ASM_SIMP_TAC[LIM_WITHIN_SEQUENTIALLY; IN_UNIV; IN_DELETE; o_DEF; SEQ_OFFSET]]);;
