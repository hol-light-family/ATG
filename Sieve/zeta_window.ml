(* ========================================================================= *)
(* The logarithmic derivative of a holomorphic function has at most simple   *)
(* poles; the Dirichlet series of the von Mangoldt function.                 *)
(*                                                                           *)
(*   LOG_DERIVATIVE_SIMPLE_POLE  If f is holomorphic and not identically     *)
(*     zero on a connected open set s and p is in s, then f has no zero in   *)
(*     a punctured ball about p, and (z - p) f'(z) / f(z) tends to a natural *)
(*     number n as z tends to p, where n = 0 exactly if f(p) is not zero     *)
(*     (n is the order of the zero; from the factorization                   *)
(*     HOLOMORPHIC_FACTOR_ZERO_NONCONSTANT of Multivariate/cauchy.ml).       *)
(*   DSERIES_MANGOLDT_ZETA  For Re s > 1, with Lambda = mangoldt and         *)
(*     zeta = riemann_zeta of Multivariate/zeta.ml,                          *)
(*       sum_{n >= 1} Lambda(n) n^(-s) = -zeta'(s)/zeta(s),                  *)
(*     the sum being dseries of Sieve/dseries.ml.                            *)
(* ========================================================================= *)
(* Pruned for this repository: 3 of the 16 theorems of this file are kept.   *)

needs "Multivariate/gamma.ml";;
needs "100/pnt.ml";;
needs "Sieve/lfun.ml";;
needs "Multivariate/cauchy.ml";;

prioritize_num(); prioritize_complex();;

let LOG_DERIVATIVE_SIMPLE_POLE_LEMMA_1 = prove
 (`!g u p. open u /\ g holomorphic_on u /\ p IN u /\ ~(g p = Cx(&0))
           ==> ((\z. (z - p) * complex_derivative g z / g z) --> Cx(&0))
               (at p)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\z. (z - p) * complex_derivative g z / g z) continuous (at p)`
  MP_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_COMPLEX_MUL THEN
    SIMP_TAC[CONTINUOUS_SUB; CONTINUOUS_AT_ID; CONTINUOUS_CONST] THEN
    MATCH_MP_TAC CONTINUOUS_COMPLEX_DIV_AT THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`g:complex->complex`; `u:complex->bool`]
        HOLOMORPHIC_COMPLEX_DERIVATIVE) THEN
      ASM_SMT_TAC[HOLOMORPHIC_ON_IMP_CONTINUOUS_ON;
        CONTINUOUS_ON_EQ_CONTINUOUS_AT; ETA_AX];
      ASM_SMT_TAC[HOLOMORPHIC_ON_IMP_CONTINUOUS_ON;
        CONTINUOUS_ON_EQ_CONTINUOUS_AT]];
    REWRITE_TAC[CONTINUOUS_AT; COMPLEX_SUB_REFL; COMPLEX_MUL_LZERO]]);;

(* ------------------------------------------------------------------------- *)
(* The logarithmic derivative of a holomorphic function f, not identically   *)
(* zero on a connected open set, has at most a simple pole at each point p,  *)
(* with residue a natural number n, which is zero exactly if f(p) is not     *)
(* zero (n is the order of the zero).                                        *)
(* ------------------------------------------------------------------------- *)

let LOG_DERIVATIVE_SIMPLE_POLE = prove
 (`!f s p.
        open s /\ connected s /\ f holomorphic_on s /\ p IN s /\
        (?w. w IN s /\ ~(f w = Cx(&0)))
        ==> ?n d. &0 < d /\ ball(p,d) SUBSET s /\
                  (!z. z IN ball(p,d) /\ ~(z = p) ==> ~(f z = Cx(&0))) /\
                  ((\z. (z - p) * complex_derivative f z / f z) --> Cx(&n))
                  (at p) /\
                  (n = 0 <=> ~(f p = Cx(&0)))`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `(f:complex->complex) p = Cx(&0)` THENL
   [MP_TAC(ISPECL [`f:complex->complex`; `s:complex->bool`; `p:complex`]
      HOLOMORPHIC_FACTOR_ZERO_NONCONSTANT) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:complex->complex` (X_CHOOSE_THEN `r:real`
     (X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC))) THEN
    MAP_EVERY EXISTS_TAC [`n:num`; `r:real`] THEN
    ASM_SIMP_TAC[LE_1; COMPLEX_ENTIRE; COMPLEX_POW_EQ_0; COMPLEX_SUB_0] THEN
    MATCH_MP_TAC LIM_TRANSFORM_AT THEN
    EXISTS_TAC
     `\z. Cx(&n) + (z - p) * complex_derivative g z / g z` THEN
    EXISTS_TAC `r:real` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
      SUBGOAL_THEN `z IN ball(p:complex,r) /\ ~(z = p)` STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[IN_BALL; DIST_SYM; DIST_NZ];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `complex_derivative f z =
        (z - p) pow n * complex_derivative g z +
        (Cx(&n) * (z - p) pow (n - 1) * Cx(&1)) * g z`
      SUBST1_TAC THENL
       [MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_DERIVATIVE THEN
        MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
        MAP_EVERY EXISTS_TAC
         [`\w. (w - p) pow n * (g:complex->complex) w`;
          `ball(p:complex,r)`] THEN
        ASM_SIMP_TAC[OPEN_BALL] THEN
        MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_MUL_AT THEN CONJ_TAC THENL
         [MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_POW_AT THEN
          COMPLEX_DIFF_TAC THEN REWRITE_TAC[COMPLEX_SUB_RZERO];
          ASM_SMT_TAC[HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE;
            HOLOMORPHIC_ON_OPEN; OPEN_BALL; complex_differentiable]];
        ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN
      SUBGOAL_THEN `?m. n = SUC m` (CHOOSE_THEN SUBST_ALL_TAC) THENL
       [EXISTS_TAC `n - 1` THEN ASM_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[SUC_SUB1; complex_pow] THEN
      SUBGOAL_THEN
       `~(z - p = Cx(&0)) /\ ~((z - p) pow m = Cx(&0)) /\
        ~((g:complex->complex) z = Cx(&0))`
      MP_TAC THENL
       [ASM_SIMP_TAC[COMPLEX_POW_EQ_0; COMPLEX_SUB_0]; ALL_TAC] THEN
      CONV_TAC COMPLEX_FIELD;
      GEN_REWRITE_TAC LAND_CONV [GSYM COMPLEX_ADD_RID] THEN
      MATCH_MP_TAC LIM_ADD THEN ASM_SMT_TAC[LIM_CONST;
        LOG_DERIVATIVE_SIMPLE_POLE_LEMMA_1; OPEN_BALL; CENTRE_IN_BALL]];
    EXISTS_TAC `0` THEN ASM_SMT_TAC[CONTINUOUS_AT_AVOID;
      HOLOMORPHIC_ON_IMP_CONTINUOUS_ON; CONTINUOUS_ON_EQ_CONTINUOUS_AT;
      OPEN_CONTAINS_BALL; IN_BALL; LOG_DERIVATIVE_SIMPLE_POLE_LEMMA_1]]);;

(* ------------------------------------------------------------------------- *)
(* The Dirichlet series of the von Mangoldt function is -zeta'/zeta.         *)
(* ------------------------------------------------------------------------- *)

let DSERIES_MANGOLDT_ZETA = prove
 (`!s. &1 < Re s
       ==> dseries (\n. Cx(mangoldt n)) s =
           --(complex_derivative riemann_zeta s / riemann_zeta s)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\n:num. Cx(&1)`; `s:complex`] DSERIES_NEG_LOG_DERIV) THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_RID; COMPLEX_NORM_CX;
                  REAL_ABS_NUM; REAL_LE_REFL] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[DSERIES_ZETA] THEN
  SUBGOAL_THEN
   `complex_derivative (dseries (\n. Cx(&1))) s =
    complex_derivative riemann_zeta s`
  SUBST1_TAC THENL
   [MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_DERIVATIVE THEN
    MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
    MAP_EVERY EXISTS_TAC [`riemann_zeta`; `{s | Re s > &1}`] THEN
    ASM_REWRITE_TAC[OPEN_HALFSPACE_RE_GT; IN_ELIM_THM; real_gt] THEN
    ASM_SMT_TAC[DSERIES_ZETA; HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE;
      COMPLEX_DIFFERENTIABLE_AT_ZETA; RE_CX];
    REWRITE_TAC[complex_div; COMPLEX_MUL_LNEG]]);;
