(* ========================================================================= *)
(* The shadow operator of the theory of harmonic Maass forms and its rule    *)
(* for the slash operator, with general lemmas on continuously               *)
(* differentiable maps, Wirtinger derivatives and Fubini's theorem on the    *)
(* complex plane.                                                            *)
(*                                                                           *)
(* For an integer k and a function f:complex->complex,                       *)
(*                                                                           *)
(*   shadow_operator k f z =                                                 *)
(*     Cx(&2) * ii * Cx(Im z zpow k) * cnj(wirtinger_dbar f z)               *)
(*                                                                           *)
(* is 2 i y^k cnj(dbar f(z)) at z = x + i y, with the Wirtinger derivative   *)
(* dbar f = (f_x + i f_y) / 2 = wirtinger_dbar f of 100/green.ml. It is the  *)
(* operator usually called xi_k in the theory of harmonic Maass forms, and   *)
(* its value on such a form is called the shadow. "n times continuously      *)
(* differentiable on s" is continuously_differentiable n s f of              *)
(* Modular/horocycle_coefficients.ml, and f_x(z) and f_y(z) are              *)
(* frechet_derivative f (at z) (Cx(&1)) and frechet_derivative f (at z) ii.  *)
(*                                                                           *)
(* Main results:                                                             *)
(*   SHADOW_OPERATOR_MODULAR_SLASH, SHADOW_OPERATOR_MODULAR_SLASH_GEN,       *)
(*     SHADOW_OPERATOR_EQ: the rules.                                        *)
(*     xi_k(f |_k g) = (xi_k f) |_(2-k) g for g in the modular group, with   *)
(*     the factor det(g)^(1-k) for an integer matrix g of positive           *)
(*     determinant; xi_k depends only on f near z.                           *)
(*   CONTINUOUSLY_DIFFERENTIABLE_MODULAR_SLASH: the slash of an n times      *)
(*     continuously differentiable function on the upper half-plane by an    *)
(*     integer matrix of positive determinant is n times continuously        *)
(*     differentiable.                                                       *)
(*                                                                           *)
(* General lemmas, in the first sections:                                    *)
(*   - CONTINUOUSLY_DIFFERENTIABLE_COMPOSE: the composition of n times       *)
(*     continuously differentiable maps; FRECHET_DERIVATIVE_SYMMETRIC,       *)
(*     CONTINUOUSLY_DIFFERENTIABLE_2_SYMMETRIC: the second derivative is     *)
(*     symmetric (for f differentiable near z whose derivatives in the       *)
(*     directions h and k are differentiable at z), from                     *)
(*     SECOND_DIFFERENCE_FRECHET_DERIVATIVE.                                 *)
(*   - Wirtinger derivatives: the derivative of a differentiable f is h |->  *)
(*     dz f * h + dbar f * cnj h (FRECHET_DERIVATIVE_WIRTINGER). The rules   *)
(*     for sums, products, conjugates, finite sums and compositions with     *)
(*     holomorphic maps (WIRTINGER_DBAR_ADD, _MUL, _VSUM, _HOLOMORPHIC_MUL,  *)
(*     _HOLOMORPHIC_COMPOSE, _CNJ_WIRTINGER_DZ) are read off the definition  *)
(*     of dbar f by the rules for the Frechet derivative of a sum, a product *)
(*     and a composition (FRECHET_DERIVATIVE_COMPLEX_MUL,                    *)
(*     FRECHET_DERIVATIVE_HOLOMORPHIC_COMPOSE).                              *)
(*   - FUBINI_COMPLEX: Fubini's theorem on complex = real^2, in the          *)
(*     coordinates complex(x,y).                                             *)
(* ========================================================================= *)
(* Pruned for this repository: 25 of the 77 theorems of this file are kept.  *)

needs "Modular/horocycle_coefficients.ml";;
needs "Modular/congruence_forms.ml";;
needs "100/green.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* General lemmas: compositions of n times continuously differentiable       *)
(* maps, and the symmetry of the second derivative.                          *)
(* ------------------------------------------------------------------------- *)

let CONTINUOUSLY_DIFFERENTIABLE_COMPOSE = prove
 (`!n (f:real^N->real^P) (g:real^M->real^N) s t.
        open s /\ open t /\
        continuously_differentiable n s g /\
        continuously_differentiable n t f /\
        (!x. x IN s ==> g x IN t)
        ==> continuously_differentiable n s (\x. f(g x))`,
  MESON_TAC[CONTINUOUSLY_DIFFERENTIABLE_CHAIN]);;

let SECOND_DIFFERENCE_FRECHET_DERIVATIVE = prove
 (`!f:real^M->real^N s z h k e.
        open s /\ z IN s /\ (!x. x IN s ==> f differentiable (at x)) /\
        (\x. frechet_derivative f (at x) h) differentiable (at z) /\ &0 < e
        ==> ?d. &0 < d /\
                !t. &0 < t /\ t < d
                    ==> norm(f(z + t % h + t % k) - f(z + t % h) -
                             f(z + t % k) + f z -
                             t pow 2 %
                             frechet_derivative
                               (\x. frechet_derivative f (at x) h) (at z) k)
                        <= e * t pow 2`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `l = frechet_derivative
          (\x. frechet_derivative (f:real^M->real^N) (at x) h) (at z)` THEN
  SUBGOAL_THEN
   `&0 < &2 * norm(h:real^M) + norm(k:real^M) + &1 /\
    &0 < norm(h:real^M) + norm(k:real^M) + &1`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[NORM_POS_LE];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [FRECHET_DERIVATIVE_WORKS]) THEN
  ASM_REWRITE_TAC[HAS_DERIVATIVE_AT_ALT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC
   `e / (&2 * norm(h:real^M) + norm(k:real^M) + &1)`)) THEN
  ASM_SIMP_TAC[REAL_LT_DIV] THEN
  DISCH_THEN(X_CHOOSE_THEN `d1:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "d1"))) THEN
  FIRST_ASSUM(MP_TAC o SPEC `z:real^M` o
    GEN_REWRITE_RULE I [OPEN_CONTAINS_BALL]) THEN
  ASM_REWRITE_TAC[SUBSET; IN_BALL; dist] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ball"))) THEN
  EXISTS_TAC `min r d1 / (norm(h:real^M) + norm(k:real^M) + &1)` THEN
  ASM_SIMP_TAC[REAL_LT_DIV; REAL_LT_MIN; REAL_LT_RDIV_EQ] THEN
  X_GEN_TAC `t:real` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!u. &0 <= u /\ u <= t
        ==> norm(u % h:real^M) <= t * norm h /\
            norm(t % k + u % h:real^M) <= t * (norm h + norm k) /\
            norm(u % h:real^M) < r /\ norm(u % h:real^M) < d1 /\
            norm(t % k + u % h:real^M) < r /\
            norm(t % k + u % h:real^M) < d1`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[NORM_TRIANGLE; REAL_LE_RMUL; NORM_MUL;
     NORM_POS_LE; real_abs];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. &0 <= drop x /\ drop x <= t
        ==> ((\u. (f:real^M->real^N)((z + t % k) + drop u % h) -
                  f(z + drop u % h) -
                  drop u % (t % (l:real^M->real^N) k))
             has_vector_derivative
             (frechet_derivative f (at ((z + t % k) + drop x % h)) h -
              frechet_derivative f (at (z + drop x % h)) h -
              t % l k)) (at x)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:real^1` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `drop x`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_SUB THEN CONJ_TAC THENL
     [MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_SUB THEN CONJ_TAC THEN
      MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_ALONG_LINE THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN USE_THEN "ball" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[VECTOR_ARITH `z - ((z + a) + b):real^M = --(a + b)`;
        VECTOR_ARITH `z - (z + b):real^M = --b`; NORM_NEG];
      REWRITE_TAC[has_vector_derivative] THEN
      MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN
      REWRITE_TAC[linear; DROP_ADD; DROP_CMUL] THEN
      CONJ_TAC THEN REPEAT GEN_TAC THEN VECTOR_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\u. (f:real^M->real^N)((z + t % k) + drop u % h) -
         f(z + drop u % h) - drop u % (t % (l:real^M->real^N) k)`;
    `\x:real^1. \v:real^1.
        drop v %
        (frechet_derivative (f:real^M->real^N)
           (at ((z + t % k) + drop x % h)) h -
         frechet_derivative f (at (z + drop x % h)) h -
         t % (l:real^M->real^N) k)`;
    `vec 0:real^1`; `lift t`] MVT_GENERAL) THEN
  ASM_REWRITE_TAC[LIFT_DROP; DROP_VEC; GSYM has_vector_derivative] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[CONTINUOUS_AT_IMP_CONTINUOUS_ON; IN_INTERVAL_1; LIFT_DROP;
     DROP_VEC; DIFFERENTIABLE_IMP_CONTINUOUS_AT;
     HAS_VECTOR_DERIVATIVE_IMP_DIFFERENTIABLE];
    ALL_TAC] THEN
  REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP; DROP_VEC; VECTOR_MUL_LZERO;
    VECTOR_ADD_RID; VECTOR_SUB_RZERO] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:real^1` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `drop x`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN
   `norm(frechet_derivative (f:real^M->real^N)
           (at ((z + t % k) + drop x % h)) h -
         frechet_derivative f (at (z + drop x % h)) h -
         t % (l:real^M->real^N) k) <= e * t`
  ASSUME_TAC THENL
   [REMOVE_THEN "d1" (fun th ->
      MP_TAC(SPEC `z + drop x % h:real^M` th) THEN
      MP_TAC(SPEC `(z + t % k) + drop x % h:real^M` th)) THEN
    ASM_SIMP_TAC[VECTOR_ARITH `((z + a) + b) - z:real^M = a + b`;
      VECTOR_ARITH `(z + b) - z:real^M = b`; LINEAR_ADD; LINEAR_CMUL] THEN
    MATCH_MP_TAC(NORM_ARITH
     `b1 + b2 <= c
      ==> norm(p1 - p0 - (lk + lh):real^N) <= b1
          ==> norm(p2 - p0 - lh) <= b2 ==> norm(p1 - p2 - lk) <= c`) THEN
    REWRITE_TAC[GSYM REAL_ADD_LDISTRIB; real_div; GSYM REAL_MUL_ASSOC] THEN
    ASM_SMT_TAC[REAL_LE_LMUL; REAL_MUL_SYM; real_div; REAL_LE_LDIV_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:real^M->real^N)(z + t % h + t % k) - f(z + t % h) -
    f(z + t % k) + f z - t pow 2 % (l:real^M->real^N) k =
    (f((z + t % k) + t % h) - f(z + t % h) - t % t % l k) -
    (f(z + t % k) - f z)`
  SUBST1_TAC THENL
   [REWRITE_TAC[VECTOR_ARITH `(z + a) + b:real^M = z + b + a`;
                VECTOR_MUL_ASSOC; REAL_POW_2] THEN
    VECTOR_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
    REAL_LE_TRANS)) THEN
  REWRITE_TAC[NORM_MUL; REAL_POW_2] THEN
  GEN_REWRITE_TAC RAND_CONV [REAL_RING `e * t * t:real = t * e * t`] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < t ==> abs t = t`; REAL_LE_LMUL_EQ]);;

let FRECHET_DERIVATIVE_SYMMETRIC = prove
 (`!f:real^M->real^N s z h k.
        open s /\ z IN s /\ (!x. x IN s ==> f differentiable (at x)) /\
        (\x. frechet_derivative f (at x) h) differentiable (at z) /\
        (\x. frechet_derivative f (at x) k) differentiable (at z)
        ==> frechet_derivative (\x. frechet_derivative f (at x) h) (at z) k =
            frechet_derivative (\x. frechet_derivative f (at x) k) (at z) h`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `a = frechet_derivative
          (\x. frechet_derivative (f:real^M->real^N) (at x) h) (at z) k` THEN
  ABBREV_TAC
   `b = frechet_derivative
          (\x. frechet_derivative (f:real^M->real^N) (at x) k) (at z) h` THEN
  ASM_CASES_TAC `a:real^N = b` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 < norm(a - b:real^N) / &3` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_ARITH `&0 < x / &3 <=> &0 < x`; NORM_POS_LT;
                    VECTOR_SUB_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`f:real^M->real^N`; `s:real^M->bool`; `z:real^M`; `h:real^M`;
    `k:real^M`; `norm(a - b:real^N) / &3`]
   SECOND_DIFFERENCE_FRECHET_DERIVATIVE) THEN
  MP_TAC(ISPECL
   [`f:real^M->real^N`; `s:real^M->bool`; `z:real^M`; `k:real^M`;
    `h:real^M`; `norm(a - b:real^N) / &3`]
   SECOND_DIFFERENCE_FRECHET_DERIVATIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d1:real` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `d2:real` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `t = min d1 d2 / &2` THEN
  SUBGOAL_THEN `&0 < t /\ t < d1 /\ t < d2` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `t:real`)) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `z + t % k + t % h:real^M = z + t % h + t % k`
  SUBST1_TAC THENL [VECTOR_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 ->
    MP_TAC(MATCH_MP (NORM_ARITH
     `norm(p - q - r + w - x:real^N) <= e /\
      norm(p - r - q + w - y:real^N) <= e
      ==> norm(x - y) <= &2 * e`) (CONJ th1 th2)))) THEN
  ASM_SIMP_TAC[GSYM VECTOR_SUB_LDISTRIB; NORM_MUL; REAL_ABS_POW; REAL_NOT_LE;
    REAL_ARITH `&0 < t ==> abs t = t`; REAL_ARITH `&2 * n / &3 * t = t * &2 * n
    / &3`] THEN
  ASM_SMT_TAC[REAL_LT_LMUL; REAL_POW_LT; NORM_SUB]);;

let CONTINUOUSLY_DIFFERENTIABLE_2_SYMMETRIC = prove
 (`!f:real^M->real^N s z h k.
        open s /\ continuously_differentiable 2 s f /\ z IN s
        ==> frechet_derivative (\x. frechet_derivative f (at x) h) (at z) k =
            frechet_derivative (\x. frechet_derivative f (at x) k) (at z) h`,
  REWRITE_TAC[CONTINUOUSLY_DIFFERENTIABLE_2] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC FRECHET_DERIVATIVE_SYMMETRIC THEN
  EXISTS_TAC `s:real^M->bool` THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* General lemmas: Wirtinger derivatives. The derivative of f at z is        *)
(* h |-> wirtinger_dz f z * h + wirtinger_dbar f z * cnj h.                  *)
(* ------------------------------------------------------------------------- *)

let FRECHET_DERIVATIVE_WIRTINGER = prove
 (`!f z h. f differentiable (at z)
           ==> frechet_derivative f (at z) h =
               wirtinger_dz f z * h + wirtinger_dbar f z * cnj h`,
  ASM_SMT_TAC[FRECHET_WIRTINGER; FRECHET_DERIVATIVE_WORKS]);;

let WIRTINGER_DBAR_COMPLEX_DIFFERENTIABLE = prove
 (`!f z. f complex_differentiable (at z) ==> wirtinger_dbar f z = Cx(&0)`,
  MESON_TAC[WIRTINGER_DBAR_EQ_ZERO;
            COMPLEX_DIFFERENTIABLE_IMP_DIFFERENTIABLE]);;

let WIRTINGER_DBAR_TRANSFORM_WITHIN_OPEN = prove
 (`!f g s z.
        open s /\ z IN s /\ (!w. w IN s ==> f w = g w)
        ==> wirtinger_dbar f z = wirtinger_dbar g z`,
  ASM_SMT_TAC[WIRTINGER_DBAR_FRECHET;
    FRECHET_DERIVATIVE_TRANSFORM_WITHIN_OPEN]);;

let WIRTINGER_DBAR_ADD = prove
 (`!f g z.
        f differentiable (at z) /\ g differentiable (at z)
        ==> wirtinger_dbar (\w. f w + g w) z =
            wirtinger_dbar f z + wirtinger_dbar g z`,
  SIMP_TAC[WIRTINGER_DBAR_FRECHET; FRECHET_DERIVATIVE_ADD] THEN
  CONV_TAC COMPLEX_RING);;

let WIRTINGER_DBAR_VSUM = prove
 (`!f:A->complex->complex s z.
        FINITE s /\ (!i. i IN s ==> (f i) differentiable (at z))
        ==> wirtinger_dbar (\w. vsum s (\i. f i w)) z =
            vsum s (\i. wirtinger_dbar (f i) z)`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[VSUM_CLAUSES; FORALL_IN_INSERT] THEN ASM_SMT_TAC[COMPLEX_VEC_0;
    WIRTINGER_DBAR_COMPLEX_DIFFERENTIABLE; COMPLEX_DIFFERENTIABLE_CONST;
    WIRTINGER_DBAR_ADD; DIFFERENTIABLE_VSUM]);;

let FRECHET_DERIVATIVE_COMPLEX_MUL = prove
 (`!f g:real^N->complex x.
        f differentiable (at x) /\ g differentiable (at x)
        ==> frechet_derivative (\w. f w * g w) (at x) =
            \h. f x * frechet_derivative g (at x) h +
                frechet_derivative f (at x) h * g x`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC FRECHET_DERIVATIVE_AT THEN
  ASM_SIMP_TAC[HAS_DERIVATIVE_BILINEAR_AT; BILINEAR_COMPLEX_MUL;
               GSYM FRECHET_DERIVATIVE_WORKS]);;

let WIRTINGER_DBAR_MUL = prove
 (`!f g z.
        f differentiable (at z) /\ g differentiable (at z)
        ==> wirtinger_dbar (\w. f w * g w) z =
            wirtinger_dbar f z * g z + f z * wirtinger_dbar g z`,
  SIMP_TAC[WIRTINGER_DBAR_FRECHET; FRECHET_DERIVATIVE_COMPLEX_MUL] THEN
  CONV_TAC COMPLEX_RING);;

let WIRTINGER_DBAR_CNJ_WIRTINGER_DZ = prove
 (`!f z. f differentiable (at z)
         ==> wirtinger_dbar (\w. cnj(f w)) z = cnj(wirtinger_dz f z)`,
  SIMP_TAC[WIRTINGER_DBAR_FRECHET; WIRTINGER_DZ_FRECHET; LINEAR_CNJ;
    FRECHET_DERIVATIVE_LINEAR_COMPOSE; CNJ_DIV; CNJ_SUB; CNJ_MUL; CNJ_II;
    CNJ_CX] THEN
  CONV_TAC COMPLEX_RING);;

let FRECHET_DERIVATIVE_HOLOMORPHIC_COMPOSE = prove
 (`!f:complex->real^N g g' z.
        (g has_complex_derivative g') (at z) /\ f differentiable (at (g z))
        ==> frechet_derivative (\w. f(g w)) (at z) =
            \h. frechet_derivative f (at (g z)) (g' * h)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[has_complex_derivative; FRECHET_DERIVATIVE_WORKS] THEN
  DISCH_THEN(MP_TAC o MATCH_MP DIFF_CHAIN_AT) THEN REWRITE_TAC[o_DEF] THEN
  DISCH_THEN(ACCEPT_TAC o SYM o MATCH_MP FRECHET_DERIVATIVE_AT));;

let WIRTINGER_DBAR_HOLOMORPHIC_COMPOSE = prove
 (`!f g g' z.
        (g has_complex_derivative g') (at z) /\ f differentiable (at (g z))
        ==> wirtinger_dbar (\w. f(g w)) z =
            wirtinger_dbar f (g z) * cnj g'`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC LAND_CONV [WIRTINGER_DBAR_FRECHET] THEN
  ASM_SIMP_TAC[FRECHET_DERIVATIVE_HOLOMORPHIC_COMPOSE; CNJ_MUL; CNJ_II;
               FRECHET_DERIVATIVE_WIRTINGER; CNJ_CX] THEN
  CONV_TAC COMPLEX_RING);;

let WIRTINGER_DBAR_HOLOMORPHIC_MUL = prove
 (`!f u u' z.
        (u has_complex_derivative u') (at z) /\ f differentiable (at z)
        ==> wirtinger_dbar (\w. u w * f w) z = u z * wirtinger_dbar f z`,
  ASM_SMT_TAC[complex_differentiable; WIRTINGER_DBAR_MUL;
    WIRTINGER_DBAR_COMPLEX_DIFFERENTIABLE;
    COMPLEX_DIFFERENTIABLE_IMP_DIFFERENTIABLE; COMPLEX_MUL_LZERO;
    COMPLEX_ADD_LID]);;

let FUBINI_COMPLEX_LEMMA1 = prove
 (`!x y:real^1.
      (lambda i. (pastecart x y)$i):complex = complex(drop x,drop y)`,
  ASM_SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_2; complex; VECTOR_2;
    pastecart; DIMINDEX_FINITE_SUM; DIMINDEX_1; ARITH; drop]);;

let FUBINI_COMPLEX_LEMMA2 = prove
 (`IMAGE (\w:real^(1,1)finite_sum. (lambda i. w$i):complex)
         (:real^(1,1)finite_sum) = (:complex)`,
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV] THEN X_GEN_TAC `z:complex` THEN
  EXISTS_TAC `pastecart (lift(Re z)) (lift(Im z))` THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_2; pastecart;
           DIMINDEX_FINITE_SUM; DIMINDEX_1; ARITH; RE_DEF; IM_DEF;
           lift]);;

let FUBINI_COMPLEX_LEMMA3 = prove
 (`dimindex(:(1,1)finite_sum) = dimindex(:2)`,
  REWRITE_TAC[DIMINDEX_FINITE_SUM; DIMINDEX_1; DIMINDEX_2] THEN
  ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* General lemmas: Fubini's theorem on the complex plane (from the           *)
(* theorem for real^(1,1)finite_sum).                                        *)
(* ------------------------------------------------------------------------- *)

let FUBINI_COMPLEX = prove
 (`!f:complex->real^N.
        f absolutely_integrable_on (:complex)
        ==> negligible {y | ~((\x. f(complex(drop x,drop y)))
                              absolutely_integrable_on (:real^1))} /\
            (\y. integral (:real^1) (\x. f(complex(drop x,drop y))))
            absolutely_integrable_on (:real^1) /\
            integral (:real^1)
              (\y. integral (:real^1) (\x. f(complex(drop x,drop y)))) =
            integral (:complex) f`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPEC `\w:real^(1,1)finite_sum. (f:complex->real^N)(lambda i. w$i)`
    FUBINI_HAS_ABSOLUTE_INTEGRAL_ALT) THEN
  REWRITE_TAC[FUBINI_COMPLEX_LEMMA1] THEN ANTS_TAC THENL
   [MP_TAC(ISPECL [`f:complex->real^N`; `(:real^(1,1)finite_sum)`;
                   `I:num->num`] ABSOLUTELY_INTEGRABLE_TWIZZLE_EQ) THEN
    REWRITE_TAC[FUBINI_COMPLEX_LEMMA3; PERMUTES_I; I_THM;
                FUBINI_COMPLEX_LEMMA2] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:complex->real^N`; `(:real^(1,1)finite_sum)`;
                 `I:num->num`] INTEGRAL_TWIZZLE_EQ) THEN
  REWRITE_TAC[FUBINI_COMPLEX_LEMMA3; PERMUTES_I; I_THM; FUBINI_COMPLEX_LEMMA2]
    THEN
  DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The shadow operator xi_k f = 2 i y^k cnj(dbar f) of integer weight k.     *)
(* ------------------------------------------------------------------------- *)

let shadow_operator = new_definition
 `shadow_operator (k:int) (f:complex->complex) (z:complex) =
        Cx(&2) * ii * Cx(Im z zpow k) * cnj(wirtinger_dbar f z)`;;

let SHADOW_OPERATOR_EQ = prove
 (`!k f g s z.
        open s /\ z IN s /\ (!w. w IN s ==> f w = g w)
        ==> shadow_operator k f z = shadow_operator k g z`,
  ASM_SMT_TAC[shadow_operator; WIRTINGER_DBAR_TRANSFORM_WITHIN_OPEN]);;

(* ------------------------------------------------------------------------- *)
(* The shadow operator and the slash operator: xi_k(f |_k g) is              *)
(* det(g)^(1-k) (xi_k f) |_(2-k) g for an integer matrix g of positive       *)
(* determinant. The slash of an n times continuously differentiable          *)
(* function is n times continuously differentiable.                          *)
(* ------------------------------------------------------------------------- *)

let WIRTINGER_DBAR_MODULAR_SLASH = prove
 (`!k g f z.
        &0 < ring_matrix_det integer_ring g /\ z IN upper_halfplane /\
        f differentiable (at (fractional_linear g z))
        ==> wirtinger_dbar (modular_slash k g f) z =
            wirtinger_dbar f (fractional_linear g z) *
            cnj(Cx(real_of_int(ring_matrix_det integer_ring g)) /
                automorphy_factor g z pow 2) /
            complex_zpow (automorphy_factor g z) k`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(automorphy_factor g z = Cx(&0))` ASSUME_TAC THENL
   [ASM_SMT_TAC[AUTOMORPHY_FACTOR_NONZERO; IN_UPPER_HALFPLANE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_slash k g f =
    \w. modular_slash k g (\z. Cx(&1)) w * (\w. f(fractional_linear g w)) w`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; MODULAR_SLASH] THEN GEN_TAC THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\w. (f:complex->complex)(fractional_linear g w)`;
    `modular_slash k g (\z. Cx(&1))`;
    `complex_derivative (modular_slash k g (\z. Cx(&1))) z`; `z:complex`]
   WIRTINGER_DBAR_HOLOMORPHIC_MUL) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE;
      HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT; OPEN_UPPER_HALFPLANE;
      HOLOMORPHIC_ON_MODULAR_SLASH; HOLOMORPHIC_ON_CONST;
      DIFFERENTIABLE_CHAIN_AT; o_DEF;
      COMPLEX_DIFFERENTIABLE_IMP_DIFFERENTIABLE; complex_differentiable;
      HAS_COMPLEX_DERIVATIVE_FRACTIONAL_LINEAR];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`f:complex->complex`; `fractional_linear g`;
    `Cx(real_of_int(ring_matrix_det integer_ring (g:int^2^2))) /
     automorphy_factor g z pow 2`; `z:complex`]
   WIRTINGER_DBAR_HOLOMORPHIC_COMPOSE) THEN
  ASM_SIMP_TAC[HAS_COMPLEX_DERIVATIVE_FRACTIONAL_LINEAR] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[MODULAR_SLASH] THEN
  CONV_TAC COMPLEX_FIELD);;

let SHADOW_OPERATOR_MODULAR_SLASH_GEN = prove
 (`!k g f z.
        &0 < ring_matrix_det integer_ring g /\ z IN upper_halfplane /\
        f differentiable (at (fractional_linear g z))
        ==> shadow_operator k (modular_slash k g f) z =
            Cx(real_of_int(ring_matrix_det integer_ring g) zpow (&1 - k)) *
            modular_slash (&2 - k) g (shadow_operator k f) z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `~(automorphy_factor g z = Cx(&0)) /\
    ~(Cx(real_of_int(ring_matrix_det integer_ring (g:int^2^2))) = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[AUTOMORPHY_FACTOR_NONZERO; IN_UPPER_HALFPLANE; CX_INJ];
    ALL_TAC] THEN
  ASM_SIMP_TAC[shadow_operator; MODULAR_SLASH;
               WIRTINGER_DBAR_MODULAR_SLASH; CX_ZPOW] THEN
  SUBGOAL_THEN
   `Cx(Im(fractional_linear g z)) =
    Cx(real_of_int(ring_matrix_det integer_ring g)) * Cx(Im z) /
    (automorphy_factor g z * cnj(automorphy_factor g z))`
  SUBST1_TAC THENL
   [REWRITE_TAC[IM_FRACTIONAL_LINEAR; COMPLEX_MUL_CNJ; CX_MUL; CX_DIV;
                CX_POW];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CNJ_DIV; CNJ_MUL; CNJ_CNJ; CNJ_ZPOW; COMPLEX_ZPOW_SUB;
    COMPLEX_ZPOW_1; COMPLEX_ZPOW_2; COMPLEX_ZPOW_DIV; COMPLEX_ZPOW_MUL] THEN
  SUBGOAL_THEN
   `~(complex_zpow (automorphy_factor g z) k = Cx(&0)) /\
    ~(complex_zpow
       (Cx(real_of_int(ring_matrix_det integer_ring (g:int^2^2)))) k =
      Cx(&0))`
  MP_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_ZPOW_EQ_0]; ALL_TAC] THEN
  UNDISCH_TAC `~(automorphy_factor g z = Cx(&0))` THEN
  UNDISCH_TAC
   `~(Cx(real_of_int(ring_matrix_det integer_ring (g:int^2^2))) =
      Cx(&0))` THEN
  CONV_TAC COMPLEX_FIELD);;

let SHADOW_OPERATOR_MODULAR_SLASH = prove
 (`!k g f z.
        g IN group_carrier modular_group /\ z IN upper_halfplane /\
        f differentiable (at (fractional_linear g z))
        ==> shadow_operator k (modular_slash k g f) z =
            modular_slash (&2 - k) g (shadow_operator k f) z`,
  ASM_SMT_TAC[IN_MODULAR_GROUP; SHADOW_OPERATOR_MODULAR_SLASH_GEN; INT_LT_01;
    int_of_num_th; REAL_ZPOW_ONE; COMPLEX_MUL_LID]);;

let CONTINUOUSLY_DIFFERENTIABLE_MODULAR_SLASH = prove
 (`!n k g f.
        &0 < ring_matrix_det integer_ring g /\
        continuously_differentiable n upper_halfplane f
        ==> continuously_differentiable n upper_halfplane
              (modular_slash k g f)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `modular_slash k g f =
    \w. modular_slash k g (\z. Cx(&1)) w * (\w. f(fractional_linear g w)) w`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; MODULAR_SLASH] THEN GEN_TAC THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_COMPLEX_MUL THEN
  REWRITE_TAC[OPEN_UPPER_HALFPLANE; ETA_AX] THEN
  ASM_SMT_TAC[CONTINUOUSLY_DIFFERENTIABLE_HOLOMORPHIC; OPEN_UPPER_HALFPLANE;
    HOLOMORPHIC_ON_MODULAR_SLASH; HOLOMORPHIC_ON_CONST;
    CONTINUOUSLY_DIFFERENTIABLE_COMPOSE; FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE;
    HOLOMORPHIC_ON_FRACTIONAL_LINEAR]);;
