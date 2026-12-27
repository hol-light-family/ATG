(* ========================================================================= *)
(* Recovering a convex dilation profile from its one-sided slopes: the last  *)
(* real-variable step of the flat diagonal law. If f is convex and           *)
(* continuous on [0,1], f 0 = 0, f h / h tends to W as h tends to 0 from     *)
(* the right, and every right difference quotient at an interior point is    *)
(* eventually at most W + e, then f 1 = W.                                   *)
(*                                                                           *)
(* Encoding: convexity on [0,1] is f real_convex_on real_interval[&0,&1];    *)
(* the limit from the right at 0 is taken in the net atreal (&0) within the  *)
(* set of positive reals; an eventual bound there is an explicit bound for   *)
(* all h with 0 < h < d, for some d > 0.                                     *)
(*                                                                           *)
(* Priority: real (prioritize_real).                                         *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
needs "Multivariate/realanalysis.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* A convex profile from its one-sided slopes.                               *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The two slope bounds at an interior point (internal).                     *)
(* ------------------------------------------------------------------------- *)

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_CONVEX_PATCH_SLOPE_LOWER = prove
 (`!f:real->real w t.
        f real_convex_on real_interval[&0,&1] /\ f(&0) = &0 /\
        ((\h. f h / h) ---> w) (atreal (&0) within {h | &0 < h}) /\
        &0 < t /\ t < &1
        ==> w <= f t / t`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPEC `atreal (&0) within {h | &0 < h}` REALLIM_UBOUND) THEN
  EXISTS_TAC `\h. (f:real->real) h / h` THEN
  ASM_REWRITE_TAC[TRIVIAL_LIMIT_ATREAL_RIGHT; EVENTUALLY_WITHINREAL] THEN
  EXISTS_TAC `t:real` THEN ASM_REWRITE_TAC[IN_ELIM_THM; REAL_SUB_RZERO] THEN
  X_GEN_TAC `h:real` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [REAL_CONVEX_ON_LEFT_SECANT]) THEN
  DISCH_THEN(MP_TAC o SPECL [`&0`; `t:real`; `h:real`]) THEN
  ASM_REWRITE_TAC[IN_REAL_INTERVAL; IN_REAL_SEGMENT; REAL_SUB_RZERO] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`]);;

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_CONVEX_PATCH_SLOPE_UPPER = prove
 (`!f:real->real w t.
        f real_convex_on real_interval[&0,&1] /\ f(&0) = &0 /\
        (!e. &0 < e
             ==> ?d. &0 < d /\
                     !h. &0 < h /\ h < d ==> (f(t + h) - f t) / h <= w + e) /\
        &0 < t /\ t < &1
        ==> f t / t <= w`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `((f:real->real) t / t - w) / &2`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `min (d / &2) ((&1 - t) / &2)`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `h = min (d / &2) ((&1 - t) / &2)` THEN
  SUBGOAL_THEN `&0 < h /\ t + h < &1` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "h" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(f:real->real) t / t <= (f(t + h) - f t) / h` MP_TAC THENL
   [ALL_TAC; UNDISCH_TAC `w < (f:real->real) t / t` THEN REAL_ARITH_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `(f:real->real)(t + h) / (t + h)` THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [REAL_CONVEX_ON_LEFT_SECANT]) THEN
    DISCH_THEN(MP_TAC o SPECL [`&0`; `t + h:real`; `t:real`]) THEN
    ASM_REWRITE_TAC[IN_REAL_INTERVAL; IN_REAL_SEGMENT; REAL_SUB_RZERO] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`;
                 REAL_ARITH `&0 < t /\ &0 < h ==> abs(t + h) = t + h`];
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [REAL_CONVEX_ON_RIGHT_SECANT]) THEN
    DISCH_THEN(MP_TAC o SPECL [`&0`; `t + h:real`; `t:real`]) THEN
    ASM_REWRITE_TAC[IN_REAL_INTERVAL; IN_REAL_SEGMENT; REAL_SUB_RZERO] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < t /\ &0 < h ==> abs(t + h) = t + h`;
                 REAL_ARITH `(t + h) - t = h`; REAL_ARITH `&0 < h ==> abs h = h`]]);;

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_CONVEX_PATCH_PRICE_EQ_OF_EVENTUALLY_INCREMENT_LE =
 prove
 (`!f:real->real w.
        f real_convex_on real_interval[&0,&1] /\
        f real_continuous_on real_interval[&0,&1] /\
        f(&0) = &0 /\
        ((\h. f h / h) ---> w) (atreal (&0) within {h | &0 < h}) /\
        (!t e. t IN real_interval(&0,&1) /\ &0 < e
               ==> ?d. &0 < d /\
                       !h. &0 < h /\ h < d
                           ==> (f(t + h) - f t) / h <= w + e)
        ==> f(&1) = w`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:real->real`; `\t:real. w * t`; `&0`; `&1`]
    REAL_CONTINUOUS_AGREE_ON_CLOSURE_INTERVAL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_CONTINUOUS_ON_LMUL; REAL_CONTINUOUS_ON_ID; REAL_LT_01] THEN
    X_GEN_TAC `t:real` THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[IN_REAL_INTERVAL]) THEN
    MP_TAC(SPEC_ALL OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_CONVEX_PATCH_SLOPE_LOWER) THEN
    MP_TAC(SPEC_ALL OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_CONVEX_PATCH_SLOPE_UPPER) THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_LE_RDIV_EQ] THEN REAL_ARITH_TAC;
    ASM_SMT_TAC[IN_REAL_INTERVAL]]);;
