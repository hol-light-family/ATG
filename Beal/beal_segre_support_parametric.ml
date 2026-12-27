(* ========================================================================= *)
(* Differentiation under the integral sign for an integrand that is          *)
(* Lipschitz in the parameter near x0 with an integrable Lipschitz constant  *)
(* and differentiable at x0 for almost every point                           *)
(* (BEAL_SEGRE_SUPPORT_HAS_DERIV_AT_INTEGRAL_OF_LIP), in the vocabulary of   *)
(* measures as densities (Beal/beal_lib_meas.ml).                            *)
(*                                                                           *)
(* This is a general statement on integrals, not one on the Segre bound; it  *)
(* is stated here because no file of the tree has it. What the tree has:     *)
(* - Multivariate/cauchy.ml: HAS_COMPLEX_DERIVATIVE_INTEGRAL, _LOCAL (the    *)
(*   parameter is complex and the integrand holomorphic in it; the proof is  *)
(*   the model: dominated convergence along an arbitrary sequence tending to *)
(*   the point).                                                             *)
(* - Autoformalization/fourier_transform.ml: DIFF_UNDER_INTEGRAL (real       *)
(*   parameter, but the integrand differentiable at EVERY parameter and      *)
(*   EVERY point with a global majorant of the derivative; the roof of       *)
(*   Beal/beal_segre_roof.ml is only Lipschitz in the score, with a          *)
(*   derivative at almost every frequency).                                  *)
(* - Beal/beal_lib_meas.ml: BEAL_MEAS_DOMINATED_CONVERGENCE (sequences) and  *)
(*   _DOMINATED_CONVERGENCE_AT_POSINFINITY; with the first the proof uses    *)
(*   BEAL_MEAS_INTEGRABLE_BOUND, _INTEGRABLE_ABS, _INTEGRABLE_CMUL,          *)
(*   _INTEGRAL_SUB, _INTEGRAL_CMUL.                                          *)
(* None of these is the Lipschitz form with an almost-everywhere derivative. *)
(*                                                                           *)
(* Encoding. The measure is a density rho with beal_meas rho; the integral   *)
(* over a set s is beal_meas_integral_on rho s (s = (:real) in               *)
(* Beal/beal_segre_roof.ml; the statement is for every Lebesgue measurable   *)
(* s, in the shape of BEAL_MEAS_DOMINATED_CONVERGENCE: almost-everywhere     *)
(* hypotheses on s are beal_meas_ae rho (\a. a IN s ==> ..)). The integrand  *)
(* is ff (parameter first), its derivative in the parameter at x0 is f'. The *)
(* neighbourhood of x0 is the interval abs(x - x0) < d. The Lipschitz        *)
(* condition, with the constant abs(bound a), is written out. The integrands *)
(* are measurable in the form (ff x) real_measurable_on (:real) (as the      *)
(* measurability hypotheses of Beal/beal_lib_meas.ml).                       *)
(* There is no measurability hypothesis on f': the derivative is an          *)
(* almost-everywhere limit of the measurable difference quotients, and       *)
(* BEAL_MEAS_DOMINATED_CONVERGENCE gives its integrability without a         *)
(* measurability hypothesis on the limit.                                    *)
(* Proof (as HAS_COMPLEX_DERIVATIVE_INTEGRAL: dominated convergence along a  *)
(* sequence). (i) For abs(x - x0) < d the integrand ff x is integrable: ff x *)
(* - ff x0 is measurable and bounded almost everywhere by abs(x - x0) *      *)
(* abs(bound a) (BEAL_MEAS_INTEGRABLE_BOUND). (ii) For a sequence x n -> x0  *)
(* with 0 < abs(x n - x0) < d the quotients (ff (x n) a - ff x0 a) / (x n -  *)
(* x0) are integrable, bounded by abs(bound a) and tend to f' a for almost   *)
(* all a in s; BEAL_MEAS_DOMINATED_CONVERGENCE gives the integrability of f' *)
(* and the limit of their integrals, which are the difference quotients of   *)
(* the integral. (iii) The limit at atreal x0 follows by contradiction: a    *)
(* sequence chosen with abs(x n - x0) < min d (1 / (n + 1)) on which the     *)
(* quotients stay away from the limit.                                       *)
(* Inputs: Beal/beal_lib_meas.ml.                                            *)
(* Used in Beal/beal_segre_roof.ml (BEAL_SEGRE_EXPOSURE).                    *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_lib_meas.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let BEAL_SEGRE_SUPPORT_HAS_DERIV_AT_INTEGRAL_OF_LIP = prove
 (`!rho s (ff:real->real->real) f' bound x0 d.
        beal_meas rho /\ real_lebesgue_measurable s /\ &0 < d /\
        (!x. abs(x - x0) < d ==> (ff x) real_measurable_on (:real)) /\
        beal_meas_integrable_on rho s (ff x0) /\
        beal_meas_integrable_on rho s bound /\
        beal_meas_ae rho
          (\a. a IN s
               ==> !x y. abs(x - x0) < d /\ abs(y - x0) < d
                         ==> abs(ff x a - ff y a) <=
                             abs(bound a) * abs(x - y)) /\
        beal_meas_ae rho
          (\a. a IN s
               ==> ((\x. ff x a) has_real_derivative f' a) (atreal x0))
        ==> beal_meas_integrable_on rho s f' /\
            ((\x. beal_meas_integral_on rho s (ff x)) has_real_derivative
             beal_meas_integral_on rho s f') (atreal x0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `abs(x0 - x0) < d` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_SUB_REFL; REAL_ABS_NUM]; ALL_TAC] THEN
  (* the integrands are integrable for parameters near x0 *)
  SUBGOAL_THEN
   `!x. abs(x - x0) < d
        ==> beal_meas_integrable_on rho s ((ff:real->real->real) x)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:real` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `beal_meas_integrable_on rho s
        (\a. (ff:real->real->real) x a - ff x0 a)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC BEAL_MEAS_INTEGRABLE_BOUND THEN
      EXISTS_TAC `\a. abs(x - x0) * abs((bound:real->real) a)` THEN
      ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[REAL_MEASURABLE_ON_LEBESGUE_MEASURABLE_SUBSET; SUBSET_UNIV;
          REAL_MEASURABLE_ON_SUB];
        ASM_SIMP_TAC[BEAL_MEAS_INTEGRABLE_CMUL; BEAL_MEAS_INTEGRABLE_ABS];
        ASM_SMT_TAC[BEAL_MEAS_AE_MONO]];
      MP_TAC(ISPECL
       [`rho:real->real`; `s:real->bool`;
        `\a. (ff:real->real->real) x a - ff x0 a`;
        `(ff:real->real->real) x0`] BEAL_MEAS_INTEGRABLE_ADD) THEN
      ASM_REWRITE_TAC[REAL_SUB_ADD; ETA_AX]];
    ALL_TAC] THEN
  (* dominated convergence of the difference quotients along a sequence *)
  SUBGOAL_THEN
   `!xs:num->real.
        (!n. &0 < abs(xs n - x0) /\ abs(xs n - x0) < d) /\
        (xs ---> x0) sequentially
        ==> beal_meas_integrable_on rho s f' /\
            ((\n. (beal_meas_integral_on rho s
                     ((ff:real->real->real) (xs n)) -
                   beal_meas_integral_on rho s (ff x0)) / (xs n - x0)) --->
             beal_meas_integral_on rho s f') sequentially`
  ASSUME_TAC THENL
   [X_GEN_TAC `xs:num->real` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`rho:real->real`; `s:real->bool`;
      `\n a. inv((xs:num->real) n - x0) *
             ((ff:real->real->real) (xs n) a - ff x0 a)`;
      `f':real->real`; `\a. abs((bound:real->real) a)`]
     BEAL_MEAS_DOMINATED_CONVERGENCE) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [GEN_TAC THEN MATCH_MP_TAC BEAL_MEAS_INTEGRABLE_CMUL THEN
        MATCH_MP_TAC BEAL_MEAS_INTEGRABLE_SUB THEN ASM_SIMP_TAC[ETA_AX];
        MATCH_MP_TAC BEAL_MEAS_INTEGRABLE_ABS THEN ASM_REWRITE_TAC[];
        X_GEN_TAC `n:num` THEN MATCH_MP_TAC BEAL_MEAS_AE_MONO THEN
        EXISTS_TAC
         `\a. a IN s
              ==> !x y. abs(x - x0) < d /\ abs(y - x0) < d
                        ==> abs((ff:real->real->real) x a - ff y a) <=
                            abs(bound a) * abs(x - y)` THEN
        ASM_REWRITE_TAC[] THEN X_GEN_TAC `a:real` THEN
        MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o SPECL [`(xs:num->real) n`; `x0:real`]) THEN
        ASM_REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_INV] THEN
        ASM_SMT_TAC[REAL_LE_LDIV_EQ];
        MATCH_MP_TAC BEAL_MEAS_AE_MONO THEN
        EXISTS_TAC
         `\a. a IN s
              ==> ((\x. (ff:real->real->real) x a) has_real_derivative f' a)
                  (atreal x0)` THEN
        ASM_REWRITE_TAC[] THEN X_GEN_TAC `a:real` THEN
        MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[HAS_REAL_DERIVATIVE_ATREAL;
          REALLIM_ATREAL; REALLIM_SEQUENTIALLY] THEN
        DISCH_TAC THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN
        ASM_SMT_TAC[REALLIM_SEQUENTIALLY]];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    ASM_SMT_TAC[BEAL_MEAS_INTEGRAL_CMUL; BEAL_MEAS_INTEGRAL_SUB;
      real_div];
    ALL_TAC] THEN
  (* the integrability of the derivative: one sequence *)
  CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `\n. x0 + d * inv(&n + &2)`) THEN
    REWRITE_TAC[REAL_ADD_SUB] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [X_GEN_TAC `n:num` THEN
        SUBGOAL_THEN `&0 < inv(&n + &2) /\ inv(&n + &2) < &1` MP_TAC THENL
         [ASM_SMT_TAC[REAL_LT_INV_EQ; REAL_INV_LT_1];
          ALL_TAC] THEN
        STRIP_TAC THEN
        ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`;
          REAL_LT_MUL] THEN
        GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
        ASM_SIMP_TAC[REAL_LT_LMUL_EQ];
        GEN_REWRITE_TAC LAND_CONV [REAL_ARITH `x0 = x0 + d * &0`] THEN
        ASM_SIMP_TAC[REALLIM_ADD; REALLIM_CONST; REALLIM_LMUL;
          REALLIM_1_OVER_N_OFFSET]];
      SIMP_TAC[]];
    ALL_TAC] THEN
  (* the derivative: if the difference quotients did not converge, a       *)
  (* sequence tending to x0 would keep them away from the limit            *)
  REWRITE_TAC[HAS_REAL_DERIVATIVE_ATREAL; REALLIM_ATREAL] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
  PURE_REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(a /\ b) <=> a ==> ~b`;
                   NOT_FORALL_THM; NOT_IMP; REAL_NOT_LT] THEN
  DISCH_THEN(MP_TAC o GEN `n:num` o SPEC `min d (inv(&n + &1))`) THEN
  ASM_REWRITE_TAC[REAL_LT_MIN; REAL_LT_INV_EQ; REAL_ARITH `&0 < &n + &1`;
    SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `xs:num->real`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `xs:num->real` o check (fun th ->
    is_forall(concl th) && type_of(fst(dest_forall(concl th))) =
                           `:num->real`)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REALLIM_SEQUENTIALLY] THEN
    X_GEN_TAC `e':real` THEN DISCH_TAC THEN
    MP_TAC(SPEC `e':real` REAL_ARCH_INV) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `N:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `N:num` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
    SUBGOAL_THEN `inv(&n + &1) <= inv(&N)` MP_TAC THENL
     [ASM_SMT_TAC[REAL_LE_INV2];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN REWRITE_TAC[REALLIM_SEQUENTIALLY] THEN
  DISCH_THEN(MP_TAC o SPEC `e:real`) THEN ASM_SMT_TAC[]);;

type_invention_error := false;;
