(* ========================================================================= *)
(* One-sided tangent prices of convex dilation profiles: a nonnegative       *)
(* convex profile vanishing at 0 has a finite nonnegative right slope at 0,  *)
(* and dilating the configuration by t > 0 multiplies it by t.               *)
(*                                                                           *)
(* Encoding: the right limit d of g at 0 is                                  *)
(* (g ---> d) (atreal (&0) within the set of positive reals);                *)
(* convexity of f on [0,r] is f real_convex_on real_interval[&0,r].          *)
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
(* The right slope at 0 of a nonnegative convex profile vanishing at 0.      *)
(* ------------------------------------------------------------------------- *)

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_EXISTS_TANGENT_PRICE = prove
 (`!f:real->real r.
        &0 < r /\
        f real_convex_on real_interval[&0,r] /\
        f(&0) = &0 /\
        (!h. h IN real_interval[&0,r] ==> &0 <= f h)
        ==> ?d. &0 <= d /\
                ((\h. f h / h) ---> d) (atreal (&0) within {h | &0 < h})`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!x y. &0 < x /\ x <= y /\ y <= r ==> (f:real->real) x / x <= f y / y`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_CASES_TAC `x:real = y` THEN
    ASM_REWRITE_TAC[REAL_LE_REFL] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [REAL_CONVEX_ON_LEFT_SECANT]) THEN
    DISCH_THEN(MP_TAC o SPECL [`&0`; `y:real`; `x:real`]) THEN
    ASM_REWRITE_TAC[IN_REAL_INTERVAL; IN_REAL_SEGMENT; REAL_SUB_RZERO] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `IMAGE (\h. (f:real->real) h / h) (real_interval(&0,r))` INF) THEN
  REWRITE_TAC[IMAGE_EQ_EMPTY; REAL_INTERVAL_EQ_EMPTY; FORALL_IN_IMAGE] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[IN_REAL_INTERVAL; REAL_LE_DIV];
    ALL_TAC] THEN
  ABBREV_TAC `d = inf (IMAGE (\h. (f:real->real) h / h) (real_interval(&0,r)))` THEN
  STRIP_TAC THEN EXISTS_TAC `d:real` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[IN_REAL_INTERVAL; REAL_LE_DIV];
    ALL_TAC] THEN
  REWRITE_TAC[REALLIM_WITHINREAL; IN_ELIM_THM; REAL_SUB_RZERO] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `d + e:real`) THEN
  ASM_REWRITE_TAC[REAL_ARITH `d + e <= d <=> ~(&0 < e)`; NOT_FORALL_THM; NOT_IMP;
                  REAL_NOT_LE; IN_REAL_INTERVAL] THEN
  DISCH_THEN(X_CHOOSE_THEN `h0:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `h0:real` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:real` THEN STRIP_TAC THEN
  SUBGOAL_THEN `d <= (f:real->real) x / x /\ f x / x <= f h0 / h0` MP_TAC THENL
   [ASM_SMT_TAC[IN_REAL_INTERVAL];
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Rescaling the argument by t > 0 multiplies the right slope by t.          *)
(* ------------------------------------------------------------------------- *)

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_TANGENT_PRICE_RESCALE = prove
 (`!f:real->real d t.
        ((\h. f h / h) ---> d) (atreal (&0) within {h | &0 < h}) /\ &0 < t
        ==> ((\h. f(t * h) / h) ---> t * d)
            (atreal (&0) within {h | &0 < h})`,
  REPEAT GEN_TAC THEN REWRITE_TAC[REALLIM_WITHINREAL; IN_ELIM_THM; REAL_SUB_RZERO] THEN
  STRIP_TAC THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e / t:real`) THEN ASM_SIMP_TAC[REAL_LT_DIV] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `k / t:real` THEN ASM_SIMP_TAC[REAL_LT_DIV] THEN
  X_GEN_TAC `h:real` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t * h:real`) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[REAL_LT_MUL; REAL_LT_RDIV_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:real->real)(t * h) / h - t * d = t * (f(t * h) / (t * h) - d)`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < h` THEN UNDISCH_TAC `&0 < t` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ABS_MUL; REAL_ARITH `&0 < t ==> abs t = t`; REAL_LT_RDIV_EQ] THEN
  REAL_ARITH_TAC);;
