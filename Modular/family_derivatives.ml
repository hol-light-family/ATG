(* ========================================================================= *)
(* Sums of families of differentiable functions: continuity of the sum and   *)
(* differentiation term by term, for families f i:real^M->real^N, i in an    *)
(* arbitrary index set k, that are normally summable (near every point the   *)
(* terms are bounded by a summable family of real numbers).                  *)
(*                                                                           *)
(*   normally_summable k s f                                                 *)
(*                      every point x of s has an open neighbourhood u and a *)
(*                      summable family b of real numbers such that          *)
(*                      norm(f i y) <= b i for all i in k and all y in s     *)
(*                      and u: normal convergence of the family on s, the    *)
(*                      hypothesis of the Weierstrass M-test near every      *)
(*                      point of s.                                          *)
(*   family_continuously_differentiable n k s f                              *)
(*                      the recursion of continuously_differentiable         *)
(*                      (Modular/horocycle_coefficients.ml) for families:    *)
(*                      for n = 0, the f i are continuous on s and the       *)
(*                      family is normally summable on s; for n + 1, the     *)
(*                      f i are differentiable at every point of s, the      *)
(*                      family is normally summable on s, and for every      *)
(*                      direction h the family of the derivatives            *)
(*                      \i x. frechet_derivative (f i) (at x) h has the      *)
(*                      property for n. It is meant for open s.              *)
(*                                                                           *)
(* Main results (family_sum, family_summable: Multivariate/family_sums.ml):  *)
(*                                                                           *)
(*   CONTINUOUS_ON_FAMILY_SUM: the sum of a normally summable family of      *)
(*     continuous functions is continuous.                                   *)
(*   FAMILY_SUM_HAS_DERIVATIVE: on an open set s let every f i have the      *)
(*     derivative f' i y at every point y, let the families \i y. f' i y h   *)
(*     be normally summable on s for every direction h, and let the family   *)
(*     \i. f i x be summable at the one point x of s. Then the sum has the   *)
(*     derivative \h. family_sum k (\i. f' i x h) at x. (The family is then  *)
(*     summable near x; on all of s it need not be, if s is not connected.)  *)
(*     FAMILY_SUM_HAS_VECTOR_DERIVATIVE is the case of one real variable,    *)
(*     and FAMILY_SUM_HAS_DERIVATIVE_BALL is the core: the derivatives exist *)
(*     on a ball about x and satisfy norm(f' i y h) <= b i * norm h there    *)
(*     for a summable family b of real numbers.                              *)
(*   FAMILY_SUM_CONTINUOUSLY_DIFFERENTIABLE, FAMILY_SUM_FRECHET_DERIVATIVE,  *)
(*     FAMILY_SUM_FRECHET_DERIVATIVE_2: on an open set the sum of an n times *)
(*     continuously differentiable family is n times continuously            *)
(*     differentiable, and its derivatives of the first and of the second    *)
(*     order are the sums of the derivatives of the terms.                   *)
(*   FAMILY_CONTINUOUSLY_DIFFERENTIABLE_2_BASIS: a criterion for n = 2 in    *)
(*     terms of partial derivatives: the f i are twice continuously          *)
(*     differentiable on the open set s, and the family, the families of its *)
(*     first derivatives along the basis vectors and the families of its     *)
(*     second derivatives along pairs of basis vectors are normally          *)
(*     summable on s.                                                        *)
(*                                                                           *)
(* Normal summability gives summability at every point                       *)
(* (NORMALLY_SUMMABLE_IMP_SUMMABLE); it depends only on the norms of the     *)
(* terms (NORMALLY_SUMMABLE_NORM), and is kept by sums, scalar multiples and *)
(* finite sums (NORMALLY_SUMMABLE_ADD, _CMUL, _VSUM).                        *)
(*                                                                           *)
(* Method. Let F be the sum of the family and F' the candidate for its       *)
(* derivative at x. The difference quotient                                  *)
(*   (F y - F x - F'(y - x)) / |y - x|                                       *)
(* is the sum over i of the difference quotients of the f i. Each of these   *)
(* tends to 0 as y tends to x, and on a ball about x on which                *)
(* norm(f' i y h) <= b i * norm h it is at most 2 b i in norm, by the mean   *)
(* value inequality; so the sum tends to 0 by dominated convergence for      *)
(* family sums (FAMILY_SUM_DOMINATED_CONVERGENCE). No continuity of the      *)
(* derivatives is used. The mean value inequality also gives the summability *)
(* of the family at the points of the ball from that at x. The bound b comes *)
(* from the majorants of the families \i y. f' i y (basis j), because a      *)
(* linear map is bounded by the sum of the norms of its values at the basis  *)
(* vectors. Continuity of the sum is dominated convergence along the net     *)
(* "at x within s". The statement for n times continuously differentiable    *)
(* families is an induction on n with                                        *)
(* CONTINUOUSLY_DIFFERENTIABLE_HAS_DERIVATIVE; in the criterion for n = 2    *)
(* the derivatives in arbitrary directions are finite linear combinations of *)
(* those along the basis vectors.                                            *)
(*                                                                           *)
(* Sources: J. Dieudonne, Foundations of Modern Analysis, chapter VIII,      *)
(* section 6 (applications of the mean value theorem: limits and series of   *)
(* differentiable mappings); R. Remmert, Theory of Complex Functions,        *)
(* chapter 3 (normal convergence of series of functions).                    *)
(* ========================================================================= *)
(* Pruned for this repository: 20 of the 30 theorems of this file are kept.  *)

needs "Modular/horocycle_coefficients.ml";;
needs "Algebra/matrix_modules.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The definitions.                                                          *)
(* ------------------------------------------------------------------------- *)

let normally_summable = new_definition
 `normally_summable (k:A->bool) (s:real^M->bool) (f:A->real^M->real^N) <=>
        !x. x IN s
            ==> ?u b. open u /\ x IN u /\
                      family_summable k (\i. lift(b i)) /\
                      !i y. i IN k /\ y IN s /\ y IN u
                            ==> norm(f i y) <= b i`;;

let family_continuously_differentiable = define
 `(family_continuously_differentiable 0 (k:A->bool) (s:real^M->bool)
                                      (f:A->real^M->real^N) <=>
        (!i. i IN k ==> f i continuous_on s) /\ normally_summable k s f) /\
  (family_continuously_differentiable (SUC n) k s f <=>
        (!i x. i IN k /\ x IN s ==> f i differentiable (at x)) /\
        normally_summable k s f /\
        (!h. family_continuously_differentiable n k s
               (\i x. frechet_derivative (f i) (at x) h)))`;;

(* ------------------------------------------------------------------------- *)
(* Normally summable families: summability at every point and the linear     *)
(* operations.                                                               *)
(* ------------------------------------------------------------------------- *)

let NORMALLY_SUMMABLE_IMP_SUMMABLE = prove
 (`!(f:A->real^M->real^N) k s x.
        normally_summable k s f /\ x IN s
        ==> family_summable k (\i. f i x)`,
  REPEAT GEN_TAC THEN ASM_SMT_TAC[normally_summable; LEFT_IMP_EXISTS_THM;
    FAMILY_SUMMABLE_COMPARISON]);;

let NORMALLY_SUMMABLE_NORM = prove
 (`!(f:A->real^M->real^N) k s.
        normally_summable k s (\i x. lift(norm(f i x))) <=>
        normally_summable k s f`,
  REWRITE_TAC[normally_summable; NORM_LIFT; REAL_ABS_NORM]);;

let NORMALLY_SUMMABLE_EQ = prove
 (`!(f:A->real^M->real^N) g k s.
        (!i x. i IN k /\ x IN s ==> f i x = g i x) /\
        normally_summable k s f
        ==> normally_summable k s g`,
  REPEAT GEN_TAC THEN REWRITE_TAC[normally_summable] THEN STRIP_TAC THEN
  X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:real^M`) THEN ASM_SIMP_TAC[]);;

let NORMALLY_SUMMABLE_0 = prove
 (`!k s. normally_summable k s (\(i:A) (x:real^M). vec 0:real^N)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[normally_summable] THEN
  X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC [`(:real^M)`; `\i:A. &0`] THEN
  REWRITE_TAC[OPEN_UNIV; IN_UNIV; NORM_0; REAL_LE_REFL; LIFT_NUM;
              FAMILY_SUMMABLE_0]);;

let NORMALLY_SUMMABLE_ADD = prove
 (`!(f:A->real^M->real^N) g k s.
        normally_summable k s f /\ normally_summable k s g
        ==> normally_summable k s (\i x. f i x + g i x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[normally_summable] THEN STRIP_TAC THEN
  X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `x:real^M`)) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u1:real^M->bool`; `b1:A->real`] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`u2:real^M->bool`; `b2:A->real`] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`u1 INTER u2:real^M->bool`; `\i:A. (b1:A->real) i + b2 i`] THEN
  ASM_SIMP_TAC[OPEN_INTER; IN_INTER; LIFT_ADD; FAMILY_SUMMABLE_ADD] THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(NORM_ARITH
   `norm(a:real^N) <= x /\ norm(b) <= y ==> norm(a + b) <= x + y`) THEN
  ASM_SIMP_TAC[]);;

let NORMALLY_SUMMABLE_CMUL = prove
 (`!(f:A->real^M->real^N) c k s.
        normally_summable k s f
        ==> normally_summable k s (\i x. c % f i x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[normally_summable] THEN DISCH_TAC THEN
  X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:real^M`) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`u:real^M->bool`; `\i:A. abs c * (b:A->real) i`] THEN
  ASM_SIMP_TAC[LIFT_CMUL; FAMILY_SUMMABLE_CMUL; NORM_MUL; REAL_LE_LMUL;
               REAL_ABS_POS]);;

let NORMALLY_SUMMABLE_VSUM = prove
 (`!(f:B->A->real^M->real^N) k s t.
        FINITE t /\ (!j. j IN t ==> normally_summable k s (f j))
        ==> normally_summable k s (\i x. vsum t (\j. f j i x))`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[VSUM_CLAUSES; NORMALLY_SUMMABLE_0; FORALL_IN_INSERT] THEN
  ASM_SMT_TAC[NORMALLY_SUMMABLE_ADD]);;

(* ------------------------------------------------------------------------- *)
(* Continuity of the sum: dominated convergence along the net at x within s. *)
(* ------------------------------------------------------------------------- *)

let CONTINUOUS_ON_FAMILY_SUM = prove
 (`!(f:A->real^M->real^N) k s.
        (!i. i IN k ==> f i continuous_on s) /\ normally_summable k s f
        ==> (\x. family_sum k (\i. f i x)) continuous_on s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[normally_summable; CONTINUOUS_ON] THEN
  STRIP_TAC THEN X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:real^M`) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`at (x:real^M) within s`; `k:A->bool`;
    `\(y:real^M) (i:A). (f:A->real^M->real^N) i y`;
    `\i:A. (f:A->real^M->real^N) i x`; `b:A->real`]
   FAMILY_SUM_DOMINATED_CONVERGENCE) THEN
  ASM_SMT_TAC[ETA_AX; EVENTUALLY_WITHIN; OPEN_CONTAINS_BALL; IN_BALL;
    DIST_SYM]);;

(* ------------------------------------------------------------------------- *)
(* The derivative of the sum, term by term. First the core: the derivatives  *)
(* exist on a ball about x and are bounded there, as linear maps, by a       *)
(* summable family of real numbers, and the family is summable at x.         *)
(* ------------------------------------------------------------------------- *)

let FAMILY_SUM_HAS_DERIVATIVE_BALL = prove
 (`!(f:A->real^M->real^N) f' b k x r.
        &0 < r /\
        (!i y. i IN k /\ y IN ball(x,r)
               ==> (f i has_derivative f' i y) (at y)) /\
        family_summable k (\i. lift(b i)) /\
        (!i y h. i IN k /\ y IN ball(x,r)
                 ==> norm(f' i y h) <= b i * norm h) /\
        family_summable k (\i. f i x)
        ==> ((\y. family_sum k (\i. f i y)) has_derivative
             (\h. family_sum k (\i. f' i x h))) (at x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!i y. i IN k /\ y IN ball(x:real^M,r)
          ==> linear((f':A->real^M->real^M->real^N) i y)`
  ASSUME_TAC THENL [ASM_MESON_TAC[has_derivative]; ALL_TAC] THEN
  (* The mean value inequality on the ball. *)
  SUBGOAL_THEN
   `!i y. i IN k /\ y IN ball(x:real^M,r)
          ==> norm((f:A->real^M->real^N) i y - f i x) <= b i * norm(y - x)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`(f:A->real^M->real^N) i`; `(f':A->real^M->real^M->real^N) i`;
      `ball(x:real^M,r)`; `(b:A->real) i`] DIFFERENTIABLE_BOUND) THEN
    ASM_SIMP_TAC[CONVEX_BALL; HAS_DERIVATIVE_AT_WITHIN; ONORM; CENTRE_IN_BALL];
    ALL_TAC] THEN
  (* Summability on the ball, and of the derivatives at x. *)
  SUBGOAL_THEN `!c. family_summable k (\i:A. lift(b i * c))`
  ASSUME_TAC THENL
   [GEN_TAC THEN ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN
    ASM_SIMP_TAC[LIFT_CMUL; FAMILY_SUMMABLE_CMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!h. family_summable k (\i. (f':A->real^M->real^M->real^N) i x h)`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC FAMILY_SUMMABLE_COMPARISON THEN
    EXISTS_TAC `\i:A. b i * norm(h:real^M)` THEN
    ASM_SIMP_TAC[CENTRE_IN_BALL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ball(x:real^M,r)
        ==> family_summable k (\i. (f:A->real^M->real^N) i y)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A->bool`; `\i:A. (f:A->real^M->real^N) i y - f i x`;
      `\i:A. (f:A->real^M->real^N) i x`] FAMILY_SUMMABLE_ADD) THEN
    ASM_REWRITE_TAC[VECTOR_ARITH `(a - b) + b:real^N = a`] THEN
    DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC FAMILY_SUMMABLE_COMPARISON THEN
    EXISTS_TAC `\i:A. b i * norm(y - x:real^M)` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[has_derivative_at] THEN CONJ_TAC THENL
   [REWRITE_TAC[linear] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[EQ_TRANS; FAMILY_SUM_EQ; LINEAR_ADD; CENTRE_IN_BALL;
        FAMILY_SUM_ADD];
      ASM_SMT_TAC[FAMILY_SUM_EQ; LINEAR_CMUL; CENTRE_IN_BALL;
        FAMILY_SUM_CMUL]];
    ALL_TAC] THEN
  (* The difference quotient of the sum is the sum of the difference *)
  (* quotients of the terms, which are dominated by 2 b i on the ball. *)
  MATCH_MP_TAC LIM_TRANSFORM_EVENTUALLY THEN
  EXISTS_TAC
   `\y. family_sum k
         (\i. inv(norm(y - x)) %
              ((f:A->real^M->real^N) i y - (f i x + f' i x (y - x))))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[EVENTUALLY_AT] THEN EXISTS_TAC `r:real` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:real^M` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(y:real^M) IN ball(x,r)` ASSUME_TAC THENL
     [ASM_SMT_TAC[IN_BALL; DIST_SYM];
      ALL_TAC] THEN
    ASM_SIMP_TAC[FAMILY_SUM_CMUL; FAMILY_SUM_SUB; FAMILY_SUM_ADD;
                 FAMILY_SUMMABLE_ADD; FAMILY_SUMMABLE_SUB];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`at (x:real^M)`; `k:A->bool`;
    `\(y:real^M) (i:A).
        inv(norm(y - x)) %
        ((f:A->real^M->real^N) i y - (f i x + f' i x (y - x)))`;
    `\i:A. (vec 0:real^N)`; `\i:A. b i * &2`]
   FAMILY_SUM_DOMINATED_CONVERGENCE) THEN
  ASM_REWRITE_TAC[FAMILY_SUM_0] THEN
  ANTS_TAC THENL [ALL_TAC; REWRITE_TAC[]] THEN CONJ_TAC THENL
   [REWRITE_TAC[EVENTUALLY_AT; dist] THEN EXISTS_TAC `r:real` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:real^M` THEN STRIP_TAC THEN
    X_GEN_TAC `i:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(y:real^M) IN ball(x,r)` ASSUME_TAC THENL
     [ASM_SMT_TAC[IN_BALL; dist; NORM_SUB];
      ALL_TAC] THEN
    REWRITE_TAC[NORM_MUL; REAL_ABS_INV; REAL_ABS_NORM] THEN
    ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN ASM_SIMP_TAC[GSYM real_div;
      REAL_LE_LDIV_EQ; GSYM REAL_MUL_ASSOC] THEN
    MATCH_MP_TAC(NORM_ARITH
     `norm(a - b:real^N) <= c /\ norm(d:real^N) <= c
      ==> norm(a - (b + d)) <= &2 * c`) THEN
    ASM_SIMP_TAC[CENTRE_IN_BALL];
    ASM_SMT_TAC[CENTRE_IN_BALL; has_derivative_at]]);;

(* ------------------------------------------------------------------------- *)
(* The general form: on an open set, with the families of the derivatives    *)
(* in every direction normally summable.                                     *)
(* ------------------------------------------------------------------------- *)

let FAMILY_SUM_HAS_DERIVATIVE = prove
 (`!(f:A->real^M->real^N) f' k s x.
        open s /\ x IN s /\
        (!i y. i IN k /\ y IN s ==> (f i has_derivative f' i y) (at y)) /\
        (!h. normally_summable k s (\i y. f' i y h)) /\
        family_summable k (\i. f i x)
        ==> ((\y. family_sum k (\i. f i y)) has_derivative
             (\h. family_sum k (\i. f' i x h))) (at x)`,
  let lemma = prove
   (`!(g:real^M->real^N) h.
        linear g
        ==> norm(g h) <=
            sum (1..dimindex(:M)) (\j. norm(g(basis j))) * norm h`,
    REPEAT STRIP_TAC THEN
    GEN_REWRITE_TAC (LAND_CONV o funpow 2 RAND_CONV)
     [GSYM BASIS_EXPANSION] THEN
    ASM_SIMP_TAC[LINEAR_VSUM; FINITE_NUMSEG] THEN
    ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN REWRITE_TAC[GSYM SUM_LMUL] THEN
    MATCH_MP_TAC VSUM_NORM_LE THEN
    ASM_SIMP_TAC[FINITE_NUMSEG; o_DEF; NORM_MUL; LINEAR_CMUL;
      REAL_LE_RMUL; NORM_POS_LE; COMPONENT_LE_NORM]) in
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `normally_summable k s
      (\(i:A) (y:real^M).
          lift(sum (1..dimindex(:M))
                   (\j. norm((f':A->real^M->real^M->real^N) i y (basis j)))))`
  MP_TAC THENL
   [ASM_SIMP_TAC[LIFT_SUM; o_DEF; NORMALLY_SUMMABLE_VSUM; FINITE_NUMSEG;
      NORMALLY_SUMMABLE_NORM];
    ALL_TAC] THEN
  REWRITE_TAC[normally_summable] THEN
  DISCH_THEN(MP_TAC o SPEC `x:real^M`) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM; NORM_LIFT] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `s INTER u:real^M->bool` OPEN_CONTAINS_BALL) THEN
  ASM_SIMP_TAC[OPEN_INTER] THEN DISCH_THEN(MP_TAC o SPEC `x:real^M`) THEN
  ASM_REWRITE_TAC[IN_INTER; SUBSET] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC FAMILY_SUM_HAS_DERIVATIVE_BALL THEN
  MAP_EVERY EXISTS_TAC [`b:A->real`; `r:real`] THEN
  ASM_SIMP_TAC[] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `y:real^M`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN TRANS_TAC REAL_LE_TRANS `sum (1..dimindex(:M)) (\j.
    norm((f':A->real^M->real^M->real^N) i y (basis j))) * norm(h:real^M)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC lemma THEN ASM_SMT_TAC[ETA_AX; has_derivative];
    ASM_SMT_TAC[REAL_LE_RMUL; NORM_POS_LE]]);;

let FAMILY_SUM_HAS_VECTOR_DERIVATIVE = prove
 (`!(f:A->real^1->real^N) f' k s x.
        open s /\ x IN s /\
        (!i y. i IN k /\ y IN s
               ==> (f i has_vector_derivative f' i y) (at y)) /\
        normally_summable k s f' /\
        family_summable k (\i. f i x)
        ==> ((\y. family_sum k (\i. f i y)) has_vector_derivative
             family_sum k (\i. f' i x)) (at x)`,
  REWRITE_TAC[has_vector_derivative] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`f:A->real^1->real^N`;
    `\(i:A) (y:real^1) (h:real^1). drop h % (f':A->real^1->real^N) i y`;
    `k:A->bool`; `s:real^1->bool`; `x:real^1`] FAMILY_SUM_HAS_DERIVATIVE) THEN
  ASM_SIMP_TAC[NORMALLY_SUMMABLE_CMUL; FAMILY_SUM_CMUL;
    NORMALLY_SUMMABLE_IMP_SUMMABLE]);;

(* ------------------------------------------------------------------------- *)
(* Families that are n times continuously differentiable.                    *)
(* ------------------------------------------------------------------------- *)

let FAMILY_CONTINUOUSLY_DIFFERENTIABLE_IMP_NORMALLY_SUMMABLE = prove
 (`!n k s (f:A->real^M->real^N).
        family_continuously_differentiable n k s f
        ==> normally_summable k s f`,
  INDUCT_TAC THEN SIMP_TAC[family_continuously_differentiable]);;

let FAMILY_CONTINUOUSLY_DIFFERENTIABLE_FRECHET_DERIVATIVE = prove
 (`!n k s (f:A->real^M->real^N) h.
        family_continuously_differentiable (SUC n) k s f
        ==> family_continuously_differentiable n k s
              (\i x. frechet_derivative (f i) (at x) h)`,
  SIMP_TAC[family_continuously_differentiable]);;

(* ------------------------------------------------------------------------- *)
(* The sum of an n times continuously differentiable family on an open set   *)
(* is n times continuously differentiable, and its derivatives of the first  *)
(* and of the second order are the sums of those of the terms.               *)
(* ------------------------------------------------------------------------- *)

let FAMILY_SUM_HAS_FRECHET_DERIVATIVE = prove
 (`!n k s (f:A->real^M->real^N) x.
        open s /\ family_continuously_differentiable (SUC n) k s f /\ x IN s
        ==> ((\x. family_sum k (\i. f i x)) has_derivative
             (\h. family_sum k (\i. frechet_derivative (f i) (at x) h)))
            (at x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[family_continuously_differentiable] THEN
  MP_TAC(ISPECL
   [`f:A->real^M->real^N`;
    `\(i:A) (y:real^M). frechet_derivative ((f:A->real^M->real^N) i) (at y)`;
    `k:A->bool`; `s:real^M->bool`; `x:real^M`] FAMILY_SUM_HAS_DERIVATIVE) THEN
  ASM_SIMP_TAC[GSYM FRECHET_DERIVATIVE_WORKS;
               FAMILY_CONTINUOUSLY_DIFFERENTIABLE_IMP_NORMALLY_SUMMABLE;
               NORMALLY_SUMMABLE_IMP_SUMMABLE]);;

let FAMILY_SUM_CONTINUOUSLY_DIFFERENTIABLE = prove
 (`!n k s (f:A->real^M->real^N).
        open s /\ family_continuously_differentiable n k s f
        ==> continuously_differentiable n s (\x. family_sum k (\i. f i x))`,
  INDUCT_TAC THENL
   [ASM_SMT_TAC[family_continuously_differentiable;
     continuously_differentiable; CONTINUOUS_ON_FAMILY_SUM];
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_HAS_DERIVATIVE THEN
    EXISTS_TAC
     `\(x:real^M) (h:real^M).
         family_sum k
           (\i:A. frechet_derivative ((f:A->real^M->real^N) i) (at x) h)` THEN
    ASM_SMT_TAC[FAMILY_SUM_HAS_FRECHET_DERIVATIVE;
      family_continuously_differentiable]]);;

let FAMILY_SUM_FRECHET_DERIVATIVE = prove
 (`!n k s (f:A->real^M->real^N) x h.
        open s /\ family_continuously_differentiable (SUC n) k s f /\ x IN s
        ==> frechet_derivative (\x. family_sum k (\i. f i x)) (at x) h =
            family_sum k (\i. frechet_derivative (f i) (at x) h)`,
  ASM_SMT_TAC[FAMILY_SUM_HAS_FRECHET_DERIVATIVE;
    HAS_FRECHET_DERIVATIVE_UNIQUE_AT]);;

let FAMILY_SUM_FRECHET_DERIVATIVE_2 = prove
 (`!n k s (f:A->real^M->real^N) x h h'.
        open s /\ family_continuously_differentiable (SUC(SUC n)) k s f /\
        x IN s
        ==> frechet_derivative
              (\x. frechet_derivative (\x. family_sum k (\i. f i x)) (at x) h)
              (at x) h' =
            family_sum k
              (\i. frechet_derivative
                     (\x. frechet_derivative (f i) (at x) h) (at x) h')`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`n:num`; `k:A->bool`; `s:real^M->bool`;
    `\(i:A) (x:real^M). frechet_derivative ((f:A->real^M->real^N) i)
                                          (at x) h`;
    `x:real^M`; `h':real^M`] FAMILY_SUM_FRECHET_DERIVATIVE) THEN
  ASM_SIMP_TAC[FAMILY_CONTINUOUSLY_DIFFERENTIABLE_FRECHET_DERIVATIVE] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN AP_THM_TAC THEN
  MATCH_MP_TAC FRECHET_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
  ASM_MESON_TAC[FAMILY_SUM_FRECHET_DERIVATIVE]);;

(* ------------------------------------------------------------------------- *)
(* The criterion for n = 2 in terms of the derivatives along the basis       *)
(* vectors. For a differentiable g the derivative in the direction h is the  *)
(* combination, with the coordinates of h, of the derivatives along the      *)
(* basis vectors; on an open set this gives the second derivatives in the    *)
(* directions h, h' as combinations of those along pairs of basis vectors.   *)
(* ------------------------------------------------------------------------- *)

let FAMILY_CONTINUOUSLY_DIFFERENTIABLE_2_BASIS = prove
 (`!k s (f:A->real^M->real^N).
        open s /\
        (!i. i IN k ==> continuously_differentiable 2 s (f i)) /\
        normally_summable k s f /\
        (!j. 1 <= j /\ j <= dimindex(:M)
             ==> normally_summable k s
                   (\i x. frechet_derivative (f i) (at x) (basis j))) /\
        (!j l. 1 <= j /\ j <= dimindex(:M) /\ 1 <= l /\ l <= dimindex(:M)
               ==> normally_summable k s
                     (\i x. frechet_derivative
                              (\x. frechet_derivative (f i) (at x) (basis j))
                              (at x) (basis l)))
        ==> family_continuously_differentiable 2 k s f`,
  let lemma1 = prove
   (`!(g:real^M->real^N) x h.
        g differentiable (at x)
        ==> frechet_derivative g (at x) h =
            vsum (1..dimindex(:M))
                 (\j. h$j % frechet_derivative g (at x) (basis j))`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP LINEAR_FRECHET_DERIVATIVE) THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM BASIS_EXPANSION] THEN
    ASM_SIMP_TAC[LINEAR_VSUM; FINITE_NUMSEG; o_DEF; LINEAR_CMUL]) in
  let lemma2 = prove
   (`!(g:real^M->real^N) s x h h'.
        open s /\ x IN s /\ (!y. y IN s ==> g differentiable (at y)) /\
        (!j. (\y. frechet_derivative g (at y) (basis j)) differentiable
             (at x))
        ==> frechet_derivative (\y. frechet_derivative g (at y) h) (at x) h' =
            vsum (1..dimindex(:M))
             (\j. h$j %
                  vsum (1..dimindex(:M))
                   (\l. h'$l %
                        frechet_derivative
                          (\y. frechet_derivative g (at y) (basis j))
                          (at x) (basis l)))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `((\y. frechet_derivative (g:real^M->real^N) (at y) h) has_derivative
       (\h'. vsum (1..dimindex(:M))
              (\j. h$j %
                   frechet_derivative
                     (\y. frechet_derivative g (at y) (basis j)) (at x) h')))
      (at x)`
    MP_TAC THENL
     [MATCH_MP_TAC HAS_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
      MAP_EVERY EXISTS_TAC
       [`\y. vsum (1..dimindex(:M))
              (\j. (h:real^M)$j %
                   frechet_derivative (g:real^M->real^N) (at y) (basis j))`;
        `s:real^M->bool`] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
        MATCH_MP_TAC lemma1 THEN ASM_SIMP_TAC[];
        ASM_SIMP_TAC[HAS_DERIVATIVE_VSUM; FINITE_NUMSEG; HAS_DERIVATIVE_CMUL;
                     ETA_AX; GSYM FRECHET_DERIVATIVE_WORKS]];
      DISCH_THEN(SUBST1_TAC o MATCH_MP HAS_FRECHET_DERIVATIVE_UNIQUE_AT) THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC VSUM_EQ THEN
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      AP_TERM_TAC THEN MATCH_MP_TAC lemma1 THEN ASM_REWRITE_TAC[]]) in
  REPEAT GEN_TAC THEN REWRITE_TAC[CONTINUOUSLY_DIFFERENTIABLE_2] THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[TWO; ONE; family_continuously_differentiable] THEN
  X_GEN_TAC `h:real^M` THEN
  CONJ_TAC THENL [ALL_TAC; X_GEN_TAC `h':real^M`] THEN
  MATCH_MP_TAC NORMALLY_SUMMABLE_EQ THENL
   [EXISTS_TAC
     `\(i:A) (x:real^M).
          vsum (1..dimindex(:M))
           (\j. (h:real^M)$j %
                frechet_derivative ((f:A->real^M->real^N) i) (at x)
                                   (basis j))` THEN
    CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC lemma1 THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[NORMALLY_SUMMABLE_VSUM; FINITE_NUMSEG; IN_NUMSEG;
                   NORMALLY_SUMMABLE_CMUL]];
    EXISTS_TAC
     `\(i:A) (x:real^M).
          vsum (1..dimindex(:M))
           (\j. (h:real^M)$j %
                vsum (1..dimindex(:M))
                 (\l. (h':real^M)$l %
                      frechet_derivative
                       (\x. frechet_derivative ((f:A->real^M->real^N) i)
                                               (at x) (basis j))
                       (at x) (basis l)))` THEN
    CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC lemma2 THEN EXISTS_TAC `s:real^M->bool` THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC NORMALLY_SUMMABLE_VSUM THEN
      REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
      X_GEN_TAC `j:num` THEN STRIP_TAC THEN
      MATCH_MP_TAC NORMALLY_SUMMABLE_CMUL THEN
      ASM_SIMP_TAC[NORMALLY_SUMMABLE_VSUM; FINITE_NUMSEG; IN_NUMSEG;
                   NORMALLY_SUMMABLE_CMUL]]]);;
